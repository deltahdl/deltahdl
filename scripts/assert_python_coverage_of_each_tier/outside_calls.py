import ast
from collections.abc import Iterator, Mapping

MODULE_CALLS: Mapping[str, frozenset[str]] = {
    "builtins": frozenset({"open"}),
    "ctypes": frozenset({"CDLL"}),
    "glob": frozenset({"glob", "iglob"}),
    "importlib": frozenset({"import_module"}),
    "io": frozenset({"open"}),
    "os": frozenset({
        "access", "chdir", "chmod", "chown", "cpu_count", "execv", "execve",
        "execvp", "link", "listdir", "lstat", "makedirs", "mkdir", "open",
        "popen", "posix_spawn", "readlink", "remove", "removedirs", "rename",
        "renames", "replace", "rmdir", "scandir", "stat", "symlink", "system",
        "truncate", "unlink", "utime", "walk",
    }),
    "os.path": frozenset({
        "exists", "getmtime", "getsize", "isdir", "isfile", "islink",
        "lexists", "realpath", "samefile",
    }),
    "pytest": frozenset({"main"}),
    "runpy": frozenset({"run_module", "run_path"}),
    "shutil": frozenset({
        "copy", "copy2", "copyfile", "copymode", "copystat", "copytree",
        "disk_usage", "make_archive", "move", "rmtree", "unpack_archive",
        "which",
    }),
    "socket": frozenset({
        "create_connection", "create_server", "getaddrinfo", "gethostbyname",
        "socket", "socketpair",
    }),
    "subprocess": frozenset({
        "Popen", "call", "check_call", "check_output", "getoutput",
        "getstatusoutput", "run",
    }),
    "tempfile": frozenset({
        "NamedTemporaryFile", "SpooledTemporaryFile", "TemporaryDirectory",
        "TemporaryFile", "mkdtemp", "mkstemp",
    }),
}

METHODS = frozenset({
    "chmod", "exec_module", "exists", "glob", "hardlink_to", "is_dir",
    "is_file", "is_symlink", "iterdir", "lstat", "mkdir", "open",
    "read_bytes", "read_text", "readlink", "rename", "resolve", "rglob",
    "rmdir", "samefile", "stat", "symlink_to", "touch", "unlink", "walk",
    "write_bytes", "write_text",
})
METHOD_THAT_REPLACES_A_FILE = "replace"

Imports = Mapping[str, str]
Function = ast.FunctionDef | ast.AsyncFunctionDef


def imported_names(tree: ast.Module) -> dict[str, str]:
    names = {"open": "builtins.open"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                bound = alias.asname or alias.name.partition(".")[0]
                names[bound] = alias.name if alias.asname else bound
        elif isinstance(node, ast.ImportFrom) and not node.level:
            for alias in node.names:
                names[alias.asname or alias.name] = f"{node.module}.{alias.name}"
    return names


def dotted_name(node: ast.expr, imports: Imports) -> str | None:
    if isinstance(node, ast.Name):
        return imports.get(node.id)
    if isinstance(node, ast.Attribute):
        owner = dotted_name(node.value, imports)
        return None if owner is None else f"{owner}.{node.attr}"
    return None


def _is_listed(dotted: str) -> bool:
    module, _, name = dotted.rpartition(".")
    return name in MODULE_CALLS.get(module, frozenset())


def _is_a_files_method(call: ast.Call, name: str) -> bool:
    if name == METHOD_THAT_REPLACES_A_FILE:
        return len(call.args) == 1 and not call.keywords
    return name in METHODS


def outside_call(call: ast.Call, imports: Imports) -> str | None:
    dotted = dotted_name(call.func, imports)
    if dotted is not None:
        if _is_listed(dotted):
            return dotted
        if dotted.count(".") < 2:
            return None
    if isinstance(call.func, ast.Attribute) and _is_a_files_method(call, call.func.attr):
        return f".{call.func.attr}"
    return None


def own_nodes(body: list[ast.stmt]) -> Iterator[ast.AST]:
    waiting: list[ast.AST] = list(body)
    while waiting:
        node = waiting.pop()
        yield node
        if isinstance(node, Function):
            waiting += [*node.decorator_list, node.args]
        else:
            waiting += ast.iter_child_nodes(node)


def outside_calls(body: list[ast.stmt], imports: Imports) -> list[str]:
    found = {
        call
        for node in own_nodes(body) if isinstance(node, ast.Call)
        for call in [outside_call(node, imports)] if call is not None
    }
    return sorted(found)
