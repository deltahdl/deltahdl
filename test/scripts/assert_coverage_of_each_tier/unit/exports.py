from typing import Any

ROOT = "/w/deltahdl"
CODE = 0
EXPANSION = 1


def region(
    span: tuple[int, int, int, int], count: int, file_id: int = 0,
    kind: int = CODE, expanded: int = 0,
) -> list[int]:
    return [*span, count, file_id, expanded, kind]


def branch(
    line: int, column: int, true_count: int, false_count: int,
    file_id: int = 0,
) -> list[int]:
    return [line, column, line, column + 1, true_count, false_count, file_id,
            0, 4]


def function(
    name: str, paths: list[str], regions: list[list[int]],
    branches: list[list[int]] | None = None,
) -> dict[str, Any]:
    return {
        "name": name,
        "count": 1,
        "regions": regions,
        "branches": branches or [],
        "filenames": [f"{ROOT}/{p}" for p in paths],
    }


def file_entry(
    path: str, lines: tuple[int, int], branches: tuple[int, int],
) -> dict[str, Any]:
    return {
        "filename": f"{ROOT}/{path}",
        "summary": {
            "lines": {"count": lines[0], "covered": lines[1]},
            "branches": {"count": branches[0], "covered": branches[1]},
        },
    }


def export(
    files: list[dict[str, Any]], functions: list[dict[str, Any]],
) -> dict[str, Any]:
    return {"data": [{"files": files, "functions": functions}]}


LOAD = function("_ZN5delta4LoadEv", ["src/a.cpp"], [region((10, 20, 12, 2), 0)])
PURE = function(
    "src/a.cpp;_ZN12_GLOBAL__N_14PureEv", ["src/a.cpp"],
    [region((1, 10, 3, 2), 1)], [branch(2, 7, 1, 0)],
)
LOAD_BODY = ("src/a.cpp", 10, 20)
A_CPP = file_entry("src/a.cpp", (6, 3), (2, 1))
