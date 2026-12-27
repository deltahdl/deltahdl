import ast
import itertools
import os
from collections.abc import Callable, Iterable, Iterator, Sequence
from types import EllipsisType

import source_reach

UNKNOWN = "$"
MOST = 400
BUDGET = 20000
Step = int | str | EllipsisType | None
Steps = tuple[Step, ...]
Bound = tuple[ast.expr, Steps]
SAME_ITEMS = {"sorted", "list", "tuple", "set", "frozenset", "reversed", "iter", "dict.fromkeys"}
SAME_PATH = {"str", "os.fspath", "os.path.abspath", "os.path.realpath", "os.path.normpath"} | {
    "os.path.expanduser"
}
JOINS = {"pathlib.Path", "pathlib.PurePath", "pathlib.PosixPath", "os.path.join"}
PLACES = {"os.getcwd": ".", "pathlib.Path.cwd": ".", "pathlib.Path.home": "~"}
KEPT = {"resolve", "absolute", "expanduser", "as_posix", "strip", "rstrip", "lstrip", "decode"}
SPLITS: dict[str, Callable[[str, list[str]], list[str]]] = {
    "split": lambda text, by: text.split(by[0] if by else None),
    "splitlines": lambda text, _: text.splitlines(),
}


def item_of(value: ast.expr) -> ast.expr:
    return ast.Subscript(value, ast.Constant(None))


def used(tree: ast.AST) -> Iterator[ast.AST]:
    named = {node.id for node in ast.walk(tree) if isinstance(node, ast.Name)}
    named |= {node.attr for node in ast.walk(tree) if isinstance(node, ast.Attribute)}
    waiting = [tree]
    while waiting:
        node = waiting.pop(0)
        yield node
        waiting += [
            inner
            for inner in ast.iter_child_nodes(node)
            if not isinstance(inner, ast.FunctionDef)
            or inner.name in named
            or inner.name.startswith("__")
            or inner.decorator_list
        ]


def above(path: str) -> str:
    known = UNKNOWN not in os.path.basename(path)
    return os.path.normpath(os.path.join(path, "..")) if known else path


def joined(parts: Iterable[str]) -> str:
    return os.path.join("", *parts) or "."


class Values:

    def __init__(
        self, tree: ast.AST, argv: Sequence[str], environ: Callable[[str], str]
    ) -> None:
        self.argv = ast.List([ast.Constant(word) for word in argv])
        self.environ = environ
        self.modules: dict[str, str] = {}
        self.bound: dict[str, list[Bound]] = {}
        self.followed: list[Bound] = []
        self.budget = BUDGET
        self.bound["__file__"] = [(self.argv, (0,))]
        nodes = list(used(tree))
        self.calls = [node for node in nodes if isinstance(node, ast.Call)]
        for node in nodes:
            self.collect(node)

    def collect(self, node: ast.AST) -> None:
        if isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.partition(".")[0]
                self.modules[alias.asname or top] = alias.name if alias.asname else top
        elif isinstance(node, ast.ImportFrom):
            for alias in node.names:
                self.modules[alias.asname or alias.name] = f"{node.module}.{alias.name}"
        elif isinstance(node, ast.Assign):
            for target in node.targets:
                self.bind(target, node.value, ())
        elif isinstance(node, ast.AnnAssign | ast.NamedExpr) and node.value is not None:
            self.bind(node.target, node.value, ())
        elif isinstance(node, ast.AugAssign):
            self.bind(node.target, ast.BinOp(node.target, node.op, node.value), ())
        elif isinstance(node, ast.For | ast.comprehension):
            self.bind(node.target, node.iter, (None,))
        elif isinstance(node, ast.FunctionDef):
            self.take_arguments(node)

    def bind(self, target: ast.expr, value: ast.expr, steps: Steps) -> None:
        if isinstance(target, ast.Name):
            self.bound.setdefault(target.id, []).append((value, steps))
        elif isinstance(target, ast.Tuple | ast.List):
            for place, inner in enumerate(target.elts):
                self.bind(inner, value, (*steps, place))
        elif isinstance(target, ast.Subscript) and not steps:
            self.bind(target.value, ast.Dict([target.slice], [value]), ())

    def take_arguments(self, function: ast.FunctionDef) -> None:
        names = [each.arg for each in (*function.args.posonlyargs, *function.args.args)]
        given = [*zip(reversed(names), reversed(function.args.defaults))]
        for call in self.calls:
            if isinstance(call.func, ast.Name) and call.func.id == function.name:
                given += zip(names, call.args)
                rest = ast.Tuple(call.args[len(names):])
                given += [(each.arg, rest) for each in [function.args.vararg] if each]
                given += [(each.arg or "", each.value) for each in call.keywords]
        for name, value in given:
            self.bound.setdefault(name, []).append((value, ()))

    def called(self, function: ast.expr) -> str:
        if isinstance(function, ast.Name):
            return self.modules.get(function.id) or self.renamed(function.id)
        if isinstance(function, ast.Attribute):
            before = self.called(function.value)
            return f"{before}.{function.attr}" if before else ""
        return ""

    def renamed(self, name: str) -> str:
        for value, steps in self.bound.get(name, ()):
            owner = value
            while isinstance(owner, ast.Attribute):
                owner = owner.value
            if isinstance(owner, ast.Name) and owner.id in self.modules and not steps:
                return self.called(value)
        return name

    def found(self, value: ast.expr, steps: Steps = ()) -> Iterator[ast.expr | None]:
        self.budget -= 1
        if self.budget < 0:
            yield None
        elif isinstance(value, ast.Name):
            yield from self.held(value.id, steps)
        elif isinstance(value, ast.Subscript) and self.called(value.value) != "os.environ":
            yield from self.found(value.value, (*self.step(value.slice), *steps))
        elif isinstance(value, ast.IfExp):
            for either in (value.body, value.orelse):
                yield from self.found(either, steps)
        elif isinstance(value, ast.BoolOp):
            for either in value.values:
                yield from self.found(either, steps)
        elif steps:
            inside = list(self.inside(value, steps[0]))
            for inner, more in inside:
                yield from self.found(inner, (*more, *steps[1:]))
            if not inside:
                yield None
        else:
            yield value

    def step(self, index: ast.expr) -> Steps:
        if isinstance(index, ast.Slice):
            return ()
        value = index.value if isinstance(index, ast.Constant) else ...
        return (value if isinstance(value, int | str | None) else ...,)

    def held(self, name: str, steps: Steps) -> Iterator[ast.expr | None]:
        known = [each for each in self.bound.get(name, ()) if each not in self.followed]
        if not known and not self.bound.get(name):
            yield None
        for each in known:
            self.followed.append(each)
            yield from list(self.found(each[0], (*each[1], *steps)))
            self.followed.pop()

    def inside(self, value: ast.expr, step: Step) -> Iterator[Bound]:
        if isinstance(value, ast.Tuple | ast.List | ast.Set):
            chosen = value.elts if not isinstance(step, int) else value.elts[step:][:1]
            for each in chosen:
                yield (each.value, (None,)) if isinstance(each, ast.Starred) else (each, ())
        elif isinstance(value, ast.Dict):
            for key, each in zip(value.keys, value.values):
                if key is not None and step is None:
                    yield key, ()
                elif step is ... or not isinstance(key, ast.Constant) or key.value == step:
                    yield each, ()
        elif isinstance(value, ast.ListComp | ast.SetComp | ast.GeneratorExp):
            yield value.elt, ()
        elif isinstance(value, ast.BinOp):
            yield from ((side, (step,)) for side in (value.left, value.right))
        elif isinstance(value, ast.Attribute) and self.called(value) == "sys.argv":
            yield self.argv, (step,)
        elif isinstance(value, ast.Attribute) and value.attr == "parents" and isinstance(step, int):
            folder = value.value
            for _ in range(step + 1):
                folder = ast.Attribute(folder, "parent")
            yield folder, ()
        elif isinstance(value, ast.Call):
            yield from self.listed(value, step)

    def listed(self, call: ast.Call, step: Step) -> Iterator[Bound]:
        name = self.called(call.func)
        method = call.func.attr if isinstance(call.func, ast.Attribute) else ""
        whose = call.func.value if isinstance(call.func, ast.Attribute) else call.func
        if name in SAME_ITEMS and call.args:
            yield call.args[0], (step,)
        elif name == "enumerate" and call.args:
            yield ast.Tuple([ast.Constant(UNKNOWN), item_of(call.args[0])]), ()
        elif name in ("zip", "itertools.product"):
            yield ast.Tuple([item_of(each) for each in call.args]), ()
        elif name in ("glob.glob", "glob.iglob") and call.args:
            yield call.args[0], ()
        elif method in ("glob", "rglob", "iterdir"):
            deep = [ast.Constant(source_reach.ANY)] if method == "rglob" else call.args[:1]
            for within in deep or [ast.Constant("*")]:
                yield ast.BinOp(whose, ast.Div(), within), ()
        elif method == "walk":
            beneath = ast.List([ast.Constant(source_reach.ANY)])
            for top in call.args[:1] if name == "os.walk" else [whose]:
                yield ast.Tuple([top, beneath, beneath]), ()
        elif method in ("items", "values", "keys"):
            yield from self.of_mapping(whose, method)
        elif method in SPLITS:
            by = sorted(set().union(*map(self.texts, call.args[:1])))
            for text in self.texts(whose):
                yield from ((ast.Constant(each), ()) for each in SPLITS[method](text, by))

    def of_mapping(self, whose: ast.expr, method: str) -> Iterator[Bound]:
        for mapping in self.found(whose):
            if isinstance(mapping, ast.Dict):
                for key, each in zip(mapping.keys, mapping.values):
                    pair = ast.Tuple([key or ast.Constant(UNKNOWN), each])
                    yield {"items": pair, "values": each}.get(method, pair.elts[0]), ()

    def spread(self, value: ast.expr) -> Iterator[ast.expr]:
        for found in self.found(value):
            words = found.elts if isinstance(found, ast.List | ast.Tuple) else []
            choices = [[*self.star(word)] for word in words]
            if any(isinstance(word, ast.Starred) for word in words):
                for chosen in itertools.islice(itertools.product(*choices), MOST):
                    yield ast.List([*itertools.chain(*chosen)])
            else:
                yield found or value

    def star(self, word: ast.expr) -> Iterator[list[ast.expr]]:
        known = [*self.found(word.value)] if isinstance(word, ast.Starred) else []
        listed = [each.elts for each in known if isinstance(each, ast.List | ast.Tuple)]
        yield from listed if listed and len(listed) == len(known) else [[word]]

    def texts(self, value: ast.expr) -> set[str]:
        found: set[str] = set()
        for each in self.found(value):
            found |= {UNKNOWN} if each is None else self.text(each)
        return found if 0 < len(found) <= MOST else {UNKNOWN}

    def product(self, parts: Iterable[ast.expr], put: Callable[[Sequence[str]], str]) -> set[str]:
        choices = [sorted(self.texts(part)) for part in parts]
        made = {put(each) for each in itertools.islice(itertools.product(*choices), MOST + 1)}
        return made if len(made) <= MOST else {UNKNOWN}

    def text(self, value: ast.expr) -> set[str]:
        found = {UNKNOWN}
        if isinstance(value, ast.Constant):
            found = {str(value.value)}
        elif isinstance(value, ast.JoinedStr):
            found = self.product(value.values, "".join)
        elif isinstance(value, ast.FormattedValue):
            found = self.texts(value.value)
        elif isinstance(value, ast.BinOp) and isinstance(value.op, ast.Add | ast.Div):
            put = "".join if isinstance(value.op, ast.Add) else joined
            found = self.product((value.left, value.right), put)
        elif isinstance(value, ast.Attribute) and value.attr == "parent":
            found = self.folders(value.value)
        elif isinstance(value, ast.Subscript) and not isinstance(value.slice, ast.Slice):
            found = self.variables(value.slice)
        elif isinstance(value, ast.Call):
            found = self.answer(value)
        return found

    def folders(self, value: ast.expr) -> set[str]:
        return set(map(above, self.texts(value)))

    def variables(self, value: ast.expr) -> set[str]:
        return {self.environ(name) for name in self.texts(value)}

    def answer(self, call: ast.Call) -> set[str]:
        name = self.called(call.func)
        if name in PLACES:
            return {PLACES[name]}
        if name in JOINS:
            return self.product(call.args, joined)
        if call.args and name in ON_FIRST:
            return ON_FIRST[name](self, call.args[0])
        if isinstance(call.func, ast.Attribute):
            return self.of_itself(call, call.func)
        return {UNKNOWN}

    def of_itself(self, call: ast.Call, method: ast.Attribute) -> set[str]:
        if method.attr in KEPT:
            return self.texts(method.value)
        if method.attr == "joinpath":
            return self.product((method.value, *call.args), joined)
        if method.attr == "with_name" and call.args:
            return self.product((ast.Attribute(method.value, "parent"), call.args[0]), joined)
        return {UNKNOWN}


ON_FIRST: dict[str, Callable[[Values, ast.expr], set[str]]] = {
    **dict.fromkeys(SAME_PATH, Values.texts),
    "os.environ.get": Values.variables,
    "os.getenv": Values.variables,
    "os.path.dirname": Values.folders,
}
