import ast
import contextlib
import operator
import os
import re
import shlex
import subprocess
import sys
from pathlib import Path
from typing import Any, Callable

REPO_ROOT = Path(__file__).resolve().parents[3]
BINARY = REPO_ROOT / "build" / "src" / "deltahdl"

CASE_MARKER_DESCRIPTOR = -1

_NO_COLOR = (
    not sys.stdout.isatty() and not os.environ.get("CI")
) or os.environ.get("NO_COLOR")

GREEN = "" if _NO_COLOR else "\033[32m"
RED = "" if _NO_COLOR else "\033[31m"
RESET = "" if _NO_COLOR else "\033[0m"


def check_binary() -> None:
    if not BINARY.exists():
        print(f"error: binary not found at {BINARY}", file=sys.stderr)
        sys.exit(1)


def write_case_marker(event: str, name: str) -> None:
    with contextlib.suppress(OSError):
        os.write(CASE_MARKER_DESCRIPTOR, f"deltahdl-case-{event} {name}\n".encode())


def print_result(passed: bool, name: str) -> None:
    if passed:
        print(f"  {GREEN}PASS{RESET}: {name}", flush=True)
    else:
        print(f"  {RED}FAIL{RESET}: {name}", flush=True)


def _captured_text(output: bytes | str | None) -> str:
    if isinstance(output, bytes):
        return output.decode(errors="replace")
    return output or ""


def _stream_section(label: str, text: str) -> str:
    if not text:
        return f"    {label}: (empty)\n"
    body = "".join(f"      {line}\n" for line in text.splitlines())
    return f"    {label}:\n{body}"


def _write_report(
    command: list[str], status: str, stdout: str, stderr: str,
) -> None:
    sys.stdout.write(
        f"    $ {shlex.join(command)}\n"
        f"    {status}\n"
        f"{_stream_section('stdout', stdout)}"
        f"{_stream_section('stderr', stderr)}"
    )
    sys.stdout.flush()


def run_reported(
    command: list[str], timeout: float, cwd: str | None = None,
) -> subprocess.CompletedProcess[str]:
    try:
        result = subprocess.run(
            command,
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
            cwd=cwd,
        )
    except subprocess.TimeoutExpired as exc:
        _write_report(
            command,
            f"timed out after {timeout} s",
            _captured_text(exc.stdout),
            _captured_text(exc.stderr),
        )
        raise
    _write_report(
        command, f"exit status {result.returncode}", result.stdout, result.stderr,
    )
    return result


def natural_sort_key(text: str) -> list[Any]:
    return [int(tok) if tok.isdigit() else tok for tok in re.split(r"(\d+)", text)]


def print_clause_breakdown(failed_by_clause: dict[str, int]) -> None:
    rows = [
        (clause, str(failed_by_clause[clause]))
        for clause in sorted(failed_by_clause, key=natural_sort_key)
    ]
    headers = ("Clause", "Failed")
    widths = [
        max(len(h), max((len(row[i]) for row in rows), default=0))
        for i, h in enumerate(headers)
    ]

    def _border(left: str, mid: str, right: str) -> str:
        return left + mid.join("─" * (w + 2) for w in widths) + right

    def _row(
        vals: tuple[str, ...] | list[str],
        aligns: list[str],
        color: str = "",
    ) -> str:
        cells = [f" {v:{a}{widths[i]}} " for i, (v, a) in enumerate(zip(vals, aligns))]
        inner = "│".join(cells)
        return f"│{color}{inner}{RESET}│" if color else "│" + inner + "│"

    print("\nPer-clause breakdown:")
    print(_border("┌", "┬", "┐"))
    print(_row(headers, ["<"] * 2))
    print(_border("├", "┼", "┤"))
    for row in rows:
        color = GREEN if row[1] == "0" else RED
        print(_row(row, ["<", ">"], color))
    print(_border("└", "┴", "┘"))


def source_text(path: str) -> str:
    return Path(path).read_text(encoding="utf-8")


def parse_metadata(path: str) -> dict[str, str]:
    match = re.search(r"/\*(.*?)\*/", source_text(path), re.DOTALL)
    if not match:
        return {}
    metadata: dict[str, str] = {}
    for line in match.group(1).splitlines():
        m = re.match(r"\s*:(\w+):\s*(.*)", line)
        if m:
            metadata[m.group(1)] = m.group(2).strip()
    return metadata


_UNARY_OPS: dict[type[ast.unaryop], Callable[[Any], Any]] = {
    ast.Not: operator.not_,
    ast.USub: operator.neg,
    ast.UAdd: operator.pos,
    ast.Invert: operator.invert,
}

_BINARY_OPS: dict[type[ast.operator], Callable[[Any, Any], Any]] = {
    ast.Add: operator.add,
    ast.Sub: operator.sub,
    ast.Mult: operator.mul,
    ast.FloorDiv: operator.floordiv,
    ast.Mod: operator.mod,
    ast.Pow: operator.pow,
    ast.LShift: operator.lshift,
    ast.RShift: operator.rshift,
    ast.BitAnd: operator.and_,
    ast.BitOr: operator.or_,
    ast.BitXor: operator.xor,
}

_COMPARE_OPS: dict[type[ast.cmpop], Callable[[Any, Any], bool]] = {
    ast.Eq: operator.eq,
    ast.NotEq: operator.ne,
    ast.Lt: operator.lt,
    ast.LtE: operator.le,
    ast.Gt: operator.gt,
    ast.GtE: operator.ge,
    ast.In: lambda a, b: operator.contains(b, a),
    ast.NotIn: lambda a, b: not operator.contains(b, a),
}


def _eval_compare(node: ast.Compare) -> bool:
    left = eval_node(node.left)
    for op, comp in zip(node.ops, node.comparators):
        right = eval_node(comp)
        if not _COMPARE_OPS[type(op)](left, right):
            return False
        left = right
    return True


def eval_node(node: ast.AST) -> Any:
    if isinstance(node, ast.Constant):
        return node.value
    if isinstance(node, ast.Compare):
        return _eval_compare(node)
    if isinstance(node, ast.BoolOp):
        vals = [eval_node(v) for v in node.values]
        return all(vals) if isinstance(node.op, ast.And) else any(vals)
    if isinstance(node, ast.UnaryOp) and type(node.op) in _UNARY_OPS:
        return _UNARY_OPS[type(node.op)](eval_node(node.operand))
    if isinstance(node, ast.BinOp) and type(node.op) in _BINARY_OPS:
        return _BINARY_OPS[type(node.op)](eval_node(node.left), eval_node(node.right))
    raise ValueError(f"Unsupported node: {type(node).__name__}")


def try_string_equality(expr: str) -> bool | None:
    m = re.match(r"\(\s*'(.*)'\s*==\s*'(.*)'\s*\)$", expr)
    if m:
        return m.group(1) == m.group(2)
    return None


def check_assertions(stdout: str, required: int) -> tuple[bool, str]:
    printed = 0
    for line in stdout.splitlines():
        match = re.search(r":assert:\s*(.*)", line)
        if not match:
            continue
        printed += 1
        expr = match.group(1).strip().replace("\0", "")
        try:
            tree = ast.parse(expr, mode="eval")
            if not eval_node(tree.body):
                return False, f"Assertion failed: {expr}"
        except (SyntaxError, ValueError):
            result = try_string_equality(expr)
            if result is None:
                return False, f"Assertion parse error: {expr}"
            if not result:
                return False, f"Assertion failed: {expr}"
    if printed < required:
        return False, (
            f"The run printed {printed} :assert: line(s),"
            f" but its source must print at least {required}"
        )
    return True, ""


_SUBCLAUSE_RE = re.compile(r"\(§(\d+(?:\.\d+)*)\)")


def reported_subclauses(stderr: str) -> list[str]:
    return _SUBCLAUSE_RE.findall(stderr)


def subclause_is_within(reported: str, clause: str) -> bool:
    clause_parts = clause.split(".")
    return reported.split(".")[: len(clause_parts)] == clause_parts
