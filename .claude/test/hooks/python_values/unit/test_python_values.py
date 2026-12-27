import ast

import pytest

import python_values
from python_values import UNKNOWN, Values
from source_reach import ANY


def asked(text: str, *argv: str) -> set[str]:
    tree = ast.parse(text)
    values = Values(tree, ["-", *argv], lambda name: f"<{name}>")
    last = [call for call in values.calls if values.called(call.func) == "show"][-1]
    return values.texts(last.args[0])


@pytest.mark.parametrize(("text", "expected"), [
    ("show('a')", {"a"}),
    ("show('a' + 'b')", {"ab"}),
    ("show('a' * 2)", {UNKNOWN}),
    ("d = 'a'\nshow(f'{d}/b.{1}')", {"a/b.1"}),
    ("d: str = 'a'\nshow(d)", {"a"}),
    ("d: str\nshow(d)", {UNKNOWN}),
    ("show(d := 'a')\nshow(d)", {"a"}),
    ("d = 'a'\nd += 'b'\nshow(d)", {"a", "ab"}),
    ("a = b = 'c'\nshow(a)", {"c"}),
    ("d = 'a' if x else 'b'\nshow(d)", {"a", "b"}),
    ("d = x or 'b'\nshow(d)", {UNKNOWN, "b"}),
    ("show(d)", {UNKNOWN}),
    ("d = d\nshow(d)", {UNKNOWN}),
    ("show(1 < 2)", {UNKNOWN}),
    ("show(f())", {UNKNOWN}),
    ("show(f()())", {UNKNOWN}),
])
def test_a_name_stands_for_each_value_it_is_given(text: str, expected: set[str]) -> None:
    assert asked(text) == expected


@pytest.mark.parametrize(("text", "expected"), [
    ("show(pathlib.Path('a') / 'b')", {"a/b"}),
    ("show(pathlib.Path('a', 'b'))", {"a/b"}),
    ("show(pathlib.Path())", {"."}),
    ("show(pathlib.Path('a') / '/b')", {"/b"}),
    ("show(os.path.join('a', 'b'))", {"a/b"}),
    ("show(Path('a').joinpath('b', 'c'))", {"a/b/c"}),
    ("show(P('a'))", {"a"}),
    ("Q = pathlib.Path\nshow(Q('a'))", {"a"}),
    ("Q = other.Path\nshow(Q('a'))", {UNKNOWN}),
    ("Q, R = pathlib.Path, 1\nshow(Q('a'))", {UNKNOWN}),
    ("show(osp.join('a', 'b'))", {"a/b"}),
    ("show(Path.cwd() / 'a')", {"./a"}),
    ("show(Path.home() / 'a')", {"~/a"}),
    ("show(os.getcwd())", {"."}),
    ("show(str(Path('a')))", {"a"}),
    ("show(str())", {UNKNOWN}),
    ("show(Path('a').resolve())", {"a"}),
    ("show(Path('a').other())", {UNKNOWN}),
    ("show(Path('a/b').with_name('c'))", {"a/c"}),
    ("show(Path('a/b').parent)", {"a"}),
    ("show(Path('a').parent)", {"."}),
    ("show(Path.cwd().parent)", {".."}),
    ("show(Path('a/b/c').parents[0])", {"a/b"}),
    ("show(Path('a/b/c').parents[1])", {"a"}),
    ("show(Path('a/b/c').parents[n])", {UNKNOWN}),
    ("show(Path(f'a/{b}').parent)", {f"a/{UNKNOWN}"}),
    ("show(Path('a').stem)", {UNKNOWN}),
    ("show(os.path.dirname('a/b'))", {"a"}),
    ("show(os.environ['A'] + '/b')", {"<A>/b"}),
    ("show(os.environ.get('A'))", {"<A>"}),
    ("show(os.getenv('A', 'b'))", {"<A>"}),
])
def test_a_path_is_put_together_as_python_does(text: str, expected: set[str]) -> None:
    imports = "import pathlib, os\nimport os.path as osp\nfrom pathlib import Path, Path as P\n"
    assert asked(imports + text) == expected


@pytest.mark.parametrize(("text", "expected"), [
    ("for p in ['a', 'b']: show(p)", {"a", "b"}),
    ("for p in ('a', *['b']): show(p)", {"a", "b"}),
    ("for p in x: show(p)", {UNKNOWN}),
    ("for p in 1, 2: show(p)", {"1", "2"}),
    ("L = ['a'] + ['b']\nfor p in L: show(p)", {"a", "b"}),
    ("for p, q in [('a', 'b')]: show(q)", {"b"}),
    ("for p, q in {'a': 'b'}.items(): show(p)", {"a"}),
    ("for p, q in {'a': 'b'}.items(): show(q)", {"b"}),
    ("for p, q in {**x, 'a': 'b'}.items(): show(p)", {UNKNOWN, "a"}),
    ("for p in {'a': 'b'}: show(p)", {"a"}),
    ("for p in {**x}: show(p)", {UNKNOWN}),
    ("for p in {'a': 'b'}.keys(): show(p)", {"a"}),
    ("for p in {'a': 'b'}.values(): show(p)", {"b"}),
    ("for p in x.values(): show(p)", {UNKNOWN}),
    ("for i, p in enumerate(['a']): show(p)", {"a"}),
    ("for p, q in zip(['a'], ['b']): show(q)", {"b"}),
    ("for p, q in itertools.product(['a'], ['b']): show(p)", {"a"}),
    ("for p in sorted({'b', 'a'}): show(p)", {"a", "b"}),
    ("for p in 'a b'.split(): show(p)", {"a", "b"}),
    ("for p in 'a,b'.split(','): show(p)", {"a", "b"}),
    ("for p in 'a\\nb'.splitlines(): show(p)", {"a", "b"}),
    ("[show(p) for p in ['a']]", {"a"}),
    ("L = [q + '.x' for q in ['a']]\nfor p in L: show(p)", {"a.x"}),
    ("for p in ['a', 'b'][:1]: show(p)", {"a", "b"}),
    ("show(['a', 'b'][1])", {"b"}),
    ("show(['a', 'b'][-1])", {"a", "b"}),
    ("show(['a', 'b'][i])", {"a", "b"}),
    ("show(['a'][5])", {UNKNOWN}),
    ("show({'k': 'a', 'l': 'b'}['k'])", {"a"}),
    ("show({'k': 'a', 'l': 'b'}[k])", {"a", "b"}),
    ("D = {}\nD['k'] = 'a'\nfor p in D.values(): show(p)", {"a"}),
    ("(D['k'], e) = 'a', 'b'\nshow(e)", {"b"}),
    ("for p in glob.glob('a/*.c'): show(p)", {"a/*.c"}),
    ("for p in Path('a').glob('*.c'): show(p)", {"a/*.c"}),
    ("for p in Path('a').rglob('*.c'): show(p)", {f"a/{ANY}"}),
    ("for p in Path('a').iterdir(): show(p)", {"a/*"}),
    ("for p in f(): show(p)", {UNKNOWN}),
    ("for r, d, fs in os.walk('a'):\n for f in fs: show(os.path.join(r, f))", {f"a/{ANY}"}),
    ("for r, d, fs in Path('a').walk():\n for f in fs: show(r / f)", {f"a/{ANY}"}),
])
def test_an_item_of_a_list_stands_for_each_it_may_be(text: str, expected: set[str]) -> None:
    head = "import glob, os, itertools\nfrom pathlib import Path\n"
    assert asked(head + text) == expected


@pytest.mark.parametrize(("text", "expected"), [
    ("def f(p): show(p)\nf('a')\nf('b')", {"a", "b"}),
    ("def f(p, q='c'): show(q)\nf('a')", {"c"}),
    ("def f(p, q='c'): show(q)\nf('a', q='b')", {"b", "c"}),
    ("def f(p): show(p)\nf(**x)", {UNKNOWN}),
    ("def f(p, /): show(p)\nf('a')", {"a"}),
    ("def f(p): show(p)\nmap(f, x)", {UNKNOWN}),
    ("show('a')\ndef f(): show('b')", {"a"}),
    ("show('a')\ndef __f__(): show('b')", {"b"}),
    ("show('a')\n@d\ndef f(): show('b')", {"b"}),
    ("show('a')\nclass C:\n def f(self): show('b')\nC().f()", {"b"}),
])
def test_an_argument_stands_for_what_the_calls_give(text: str, expected: set[str]) -> None:
    assert asked(text) == expected


@pytest.mark.parametrize(("text", "expected"), [
    ("show(sys.argv[1])", {"a"}),
    ("show(sys.argv[3])", {UNKNOWN}),
    ("for p in sys.argv[1:]: show(p)", {"-", "a", "b"}),
    ("_, p, q = sys.argv\nshow(q)", {"b"}),
    ("show(__file__)", {"-"}),
])
def test_an_argument_of_the_script_is_the_word_given(text: str, expected: set[str]) -> None:
    assert asked(f"import sys\n{text}", "a", "b") == expected


@pytest.mark.parametrize("text", [
    f"show({' + '.join(['x[0]'] * 9)})\nx = [{', '.join(repr(str(each)) for each in range(9))}]",
    f"for p in {list(range(python_values.MOST + 1))}: show(p)",
    "\n".join(f"a{each} = a{each + 1} or a{each + 1}" for each in range(20)) + "\nshow(a0)",
])
def test_what_has_too_many_values_is_not_known(text: str) -> None:
    joined = text.replace("x[0]", "x[i]")
    assert UNKNOWN in asked(joined)


@pytest.mark.parametrize(("text", "expected"), [
    ("def f(*a):\n    show(['ls', *a])\nf('a')\nf('b', 'c')", [["ls", "a"], ["ls", "b", "c"]]),
    ("def f(at, *a):\n    show([*a])\nf('x', 'push')", [["push"]]),
    ("def f(*a):\n    show(a)\nf('ls', '-l')", [["ls", "-l"]]),
    ("A = ['add', '.']\nshow(['git', *A])", [["git", "add", "."]]),
    ("for w in (['a'], ['b']):\n    show([*w, 'c'])", [["a", "c"], ["b", "c"]]),
    ("show(['git', *unknown])", [["git", "$"]]),
    ("show(unknown)", []),
])
def test_the_words_a_star_stands_for_are_those_of_each_call(
    text: str, expected: list[list[str]]
) -> None:
    values = python_values.Values(ast.parse(text), ["-"], str)
    call = next(each for each in values.calls if values.called(each.func) == "show")
    found = [
        [word for each in chosen.elts for word in sorted(values.texts(each))]
        for chosen in values.spread(call.args[0])
        if isinstance(chosen, ast.List | ast.Tuple)
    ]
    assert found == expected
