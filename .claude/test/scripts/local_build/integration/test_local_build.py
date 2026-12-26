import json
import re
import shutil
import sys
from collections.abc import Callable
from pathlib import Path
from types import SimpleNamespace
from typing import Any

import pytest

import local_build

NAIVE = "src/na\u00efve.cpp"
SOURCES = {
    "src/a.cpp": '#include "a.h"\n#include "z.h"\n',
    NAIVE: "int N();\n",
    "src/z.cpp": "",
    "src/z.h": "int Z();\n",
    "src/a.h": "#include <span>\n",
    "src/b.h": "int B();\n",
    "src/lonely.h": "int L();\n",
    "src/ring/one.h": '#include "ring/two.h"\n',
    "src/ring/two.h": '#include "ring/one.h"\n',
    "src/same.h": "",
    "src/simulator/vpi_user.h": "int V();\n",
    "lib/cpp/c.cpp": '#include <span>\n#  include "x/c.h"\n',
    "lib/cpp/x/c.h": "int C();\n",
    "lib/cpp/x/inner.h": "int I();\n",
    "lib/cpp/x/middle.h": '#include "x/inner.h"\n#include "y/twin.h"\n',
    "lib/cpp/x/outer.h": '#include "x/middle.h"\n#include "x/turn.h"\n',
    "lib/cpp/x/turn.h": '#include "x/outer.h"\n',
    "lib/cpp/y/twin.h": "",
    "lib/cpp/z/twin.h": "",
    "test/src/unit/test_a.cpp": (
        '#include "b.h"\n#include "simulator/vpi_user.h"\n#include "helpers.h"\n'
        '#include "x/outer.h"\n'
    ),
    "test/src/helpers.h": "",
    "test/src/same.h": "",
    "test/a.sv": "module m; endmodule\n",
    "README.md": "A repository.\n",
}
UNITS = ("src/a.cpp", "lib/cpp/c.cpp", "test/src/unit/test_a.cpp", "src/z.cpp", NAIVE)
pytestmark = pytest.mark.usefixtures("tools")
GOOGLETEST = "https://github.com/google/googletest/archive/refs/tags/v1.17.0.tar.gz"


@pytest.fixture(name="local")
def fixture_local(
    repository: Path,
    push: Callable[[dict[str, str]], str],
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> Callable[..., list[str]]:
    push(SOURCES)
    root = repository / "build-local"
    places = {
        "REPO": repository,
        "ROOT": root,
        "TREE": root / "tree",
        "OUT": root / "out",
        "LINT": root / "lint",
        "LOGS": root / "logs",
        "CXX": "a-clang++",
        "CC": "a-clang",
        "SANITIZERS": "OFF",
        "JOBS": "3",
    }
    for name, value in places.items():
        monkeypatch.setattr(local_build, name, value)
    monkeypatch.setattr(local_build.git, "__kwdefaults__", {"cwd": repository})

    def run(*arguments: str) -> list[str]:
        monkeypatch.setattr(sys, "argv", ["local_build.py", *arguments])
        local_build.main()
        return capsys.readouterr().out.splitlines()

    return run


@pytest.fixture(name="refused")
def fixture_refused(local: Callable[..., list[str]]) -> Callable[..., str]:
    def run(*arguments: str) -> str:
        with pytest.raises(SystemExit) as stop:
            local(*arguments)
        return str(stop.value.code)

    return run


@pytest.fixture(name="synced")
def fixture_synced(local: Callable[..., list[str]]) -> Path:
    local("sync")
    return local_build.TREE


@pytest.fixture(name="linted")
def fixture_linted(synced: Path, tools: SimpleNamespace) -> Callable[..., None]:
    def serve(**given: Any) -> None:
        units = [
            {
                "directory": "/lint",
                "file": str(synced / unit),
                "command": f"clang++ -I{synced}/src -o out.o -c {synced / unit}",
            }
            for unit in UNITS
        ]
        tools.serve(**{
            "units": (
                units + [{"directory": "/lint", "file": "/googletest/a.cc", "command": "clang++"}]
            ),
            **given,
        })

    serve()
    return serve


@pytest.fixture(name="tidied")
def fixture_tidied(tools: SimpleNamespace) -> Callable[[], dict[str, list[str]]]:
    def read() -> dict[str, list[str]]:
        lints = [call for call in tools.calls() if "run-clang-tidy" in call]
        return {
            next(word for word in call if word.startswith("-config-file=")).rsplit("/", 1)[1]: [
                word.split("/tree/", 1)[1] for word in call if word.endswith("$")
            ]
            for call in lints
        }

    return read


def test_the_tree_holds_the_commit_and_not_the_working_copy(
    repository: Path, local: Callable[..., list[str]]
) -> None:
    (repository / "src/a.h").write_text("int changed;\n")
    local("sync")
    assert (local_build.TREE / "src/a.h").read_text() == SOURCES["src/a.h"]


def test_a_second_sync_drops_what_was_changed_and_added(
    synced: Path, local: Callable[..., list[str]]
) -> None:
    (synced / "src/a.h").write_text("int changed;\n")
    (synced / "src/new.h").write_text("")
    local("sync")
    assert (
        ((synced / "src/a.h").read_text(), (synced / "src/new.h").exists())
        == (SOURCES["src/a.h"], False)
    )


def test_another_commit_can_be_named(
    local: Callable[..., list[str]], push: Callable[[dict[str, str]], str]
) -> None:
    push({"src/a.h": "int newer;\n"})
    local("sync", "--rev", "HEAD~1")
    assert (local_build.TREE / "src/a.h").read_text() == SOURCES["src/a.h"]


def test_a_file_is_laid_over_the_path_it_is_given_for(
    local: Callable[..., list[str]], tmp_path: Path
) -> None:
    (tmp_path / "a=copy").write_text("int laid;\n")
    local("sync", "--file", f"src/deep/new.h={tmp_path / 'a=copy'}")
    assert (local_build.TREE / "src/deep/new.h").read_text() == "int laid;\n"


def test_the_files_of_a_stage_are_laid_over_the_paths_of_their_names(
    local: Callable[..., list[str]], tmp_path: Path
) -> None:
    stage = tmp_path / "stage"
    stage.mkdir()
    paths = ("src/a.h", "lib/cpp/x/c.h", NAIVE)
    for path in paths:
        (stage / Path(path).name).write_text(f"int {Path(path).name[0]};\n")
    last = local("sync", "--stage", str(stage))[-1]
    laid = [(local_build.TREE / path).read_text() for path in paths]
    assert (laid, last.endswith("with 3 file(s) laid over it")) == (
        ["int a;\n", "int c;\n", "int n;\n"], True
    )


@pytest.mark.parametrize(("name", "message"), [
    ("unknown.h", "matches 0 tracked files (none); give it with --file"),
    ("same.h", "matches 2 tracked files (src/same.h, test/src/same.h); give it with --file"),
    ("folder/a.h", "folder is not a file; --stage lays only the files of"),
])
def test_a_stage_that_does_not_say_where_everything_goes_is_refused(
    refused: Callable[..., str], tmp_path: Path, name: str, message: str
) -> None:
    path = tmp_path / "stage" / name
    path.parent.mkdir(parents=True)
    path.write_text("")
    assert message in refused("sync", "--stage", str(tmp_path / "stage"))


@pytest.mark.parametrize(
    ("given", "message"),
    [
        ("src/a.h", "--file takes REPO_PATH=FILE, not 'src/a.h'"),
        ("src/a.h=/no/such", "no such file: /no/such"),
    ],
)
def test_a_file_that_cannot_be_laid_is_refused(
    refused: Callable[..., str], given: str, message: str
) -> None:
    assert refused("sync", "--file", given) == message


@pytest.mark.parametrize("arguments", [["build", "a"], ["test", "a"], ["tidy"], ["run"]])
def test_nothing_is_built_or_linted_before_a_sync(
    refused: Callable[..., str], arguments: list[str]
) -> None:
    assert refused(*arguments) == "build-local/tree does not exist yet: run sync first"


@pytest.mark.usefixtures("synced")
@pytest.mark.parametrize("command", ["build", "test"])
def test_nothing_is_built_for_a_name_that_may_stand_for_every_target(
    refused: Callable[..., str], tools: SimpleNamespace, command: str
) -> None:
    said = refused(command, "a", "all")
    assert (said.partition(";")[0], tools.calls()) == ("all may stand for every target", [])


def test_a_first_build_is_configured_and_builds_every_target_at_once(
    synced: Path, local: Callable[..., list[str]], tools: SimpleNamespace
) -> None:
    tools.serve(targets={"a": {}, "b": {}})
    local("build", "a", "b")
    out = str(local_build.OUT)
    assert tools.calls() == [
        [
            "cmake",
            "-S",
            str(synced),
            "-B",
            out,
            "-G",
            "Ninja",
            "-DCMAKE_CXX_COMPILER=a-clang++",
            "-DCMAKE_C_COMPILER=a-clang",
            "-DCMAKE_BUILD_TYPE=Debug",
            "-DCMAKE_CXX_FLAGS_DEBUG=-gline-tables-only",
            "-DCMAKE_C_FLAGS_DEBUG=-gline-tables-only",
            "-DDELTAHDL_SANITIZERS=OFF",
        ],
        ["cmake", "--build", out, "--parallel", "3", "--target", "a", "b"],
    ]


def test_a_later_build_keeps_what_was_built(
    synced: Path, local: Callable[..., list[str]], tools: SimpleNamespace
) -> None:
    tools.serve(targets={"a": {}})
    for _ in range(2):
        local("build", "a")
    assert tools.calls()[2] == ["cmake", "-S", str(synced), "-B", str(local_build.OUT)]


@pytest.mark.usefixtures("synced")
@pytest.mark.parametrize(
    "old",
    [
        "CMAKE_CXX_COMPILER:PATH=g++\nCMAKE_GENERATOR:INTERNAL=Ninja\n",
        "CMAKE_CXX_COMPILER:PATH=a-clang++\n",
        "CMAKE_CXX_COMPILER:PATH=a-clang++\nCMAKE_GENERATOR:INTERNAL=Unix Makefiles\n",
    ],
)
def test_a_build_made_with_other_tools_is_started_afresh(
    local: Callable[..., list[str]], tools: SimpleNamespace, old: str
) -> None:
    tools.serve(targets={"a": {}})
    local_build.OUT.mkdir()
    (local_build.OUT / "CMakeCache.txt").write_text(old)
    (local_build.OUT / "stale").write_text("")
    local("build", "a")
    assert ((local_build.OUT / "stale").exists(), "-G" in tools.calls()[0]) == (False, True)


@pytest.mark.usefixtures("synced")
def test_make_is_used_where_there_is_no_ninja(
    local: Callable[..., list[str]], tools: SimpleNamespace, monkeypatch: pytest.MonkeyPatch
) -> None:
    tools.serve(targets={"a": {}})
    monkeypatch.setattr(shutil, "which", lambda name: None)
    local("build", "a")
    assert tools.calls()[0][5:7] == ["-G", "Unix Makefiles"]


@pytest.mark.usefixtures("synced")
def test_a_target_that_does_not_build_stops_the_program(refused: Callable[..., str]) -> None:
    assert refused("test", "missing").startswith("command failed with exit code 1: cmake --build")


@pytest.mark.usefixtures("synced")
@pytest.mark.parametrize(
    ("arguments", "ending"), [([], ""), (["--filter", "A.*"], " --gtest_filter=A.*")]
)
def test_one_test_is_run_with_the_filter_given(
    local: Callable[..., list[str]], tools: SimpleNamespace, arguments: list[str], ending: str
) -> None:
    tools.serve(targets={"a": {}})
    assert local("test", "a", *arguments)[-1] == f"+ {local_build.OUT / 'test/a'}{ending}"


@pytest.mark.usefixtures("synced")
def test_one_failing_test_stops_the_program(
    refused: Callable[..., str], tools: SimpleNamespace
) -> None:
    tools.serve(targets={"a": {"code": 1}})
    assert refused("test", "a") == f"command failed with exit code 1: {local_build.OUT / 'test/a'}"


@pytest.mark.usefixtures("synced")
def test_several_tests_are_each_reported_once(
    local: Callable[..., list[str]], tools: SimpleNamespace
) -> None:
    tools.serve(targets={"a": {}, "b": {"text": "nothing"}})
    printed = local("test", "a", "b", "a")
    assert (sorted(printed[-3:-1]), printed[-1]) == (
        ["passed: a [  PASSED  ] 1 test.", "passed: b no PASSED line"],
        "all 2 test targets passed",
    )


@pytest.mark.usefixtures("synced")
def test_each_of_several_tests_is_run_in_its_own_folder_with_the_filter(
    local: Callable[..., list[str]], tools: SimpleNamespace
) -> None:
    tools.serve(targets={"a": {"at": ["one"]}, "b": {"at": ["two"]}})
    local("test", "a", "b", "--filter", "A.*")
    firsts = [(local_build.LOGS / f"{name}.log").read_text().splitlines()[0] for name in ("a", "b")]
    assert firsts == [
        f"{(local_build.OUT / folder).resolve()} --gtest_filter=A.*" for folder in ("one", "two")
    ]


@pytest.mark.usefixtures("synced")
def test_every_failing_test_of_several_is_named(
    refused: Callable[..., str], tools: SimpleNamespace
) -> None:
    tools.serve(targets={"c": {"code": 1}, "b": {}, "a": {"code": 2}})
    assert refused("test", "c", "b", "a") == "2 of 3 test targets failed: a, c"


def test_a_failing_test_of_several_is_shown_by_its_last_lines(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    log = tmp_path / "a.log"
    log.write_text("\n".join(f"line {number}" for number in range(50)))
    passed = local_build.report("a", 2, log)
    printed = capsys.readouterr().out.splitlines()
    assert (passed, printed[0], printed[1], len(printed)) == (
        False,
        f"FAILED: a (exit code 2); its last 40 lines, all of them in {log}:",
        "  line 10",
        41,
    )


@pytest.mark.usefixtures("synced")
@pytest.mark.parametrize(("at", "count"), [([], 0), (["test", "other"], 2)])
def test_a_test_whose_binary_is_not_the_only_one_is_refused(
    refused: Callable[..., str], tools: SimpleNamespace, at: list[str], count: int
) -> None:
    tools.serve(targets={"a": {"at": at}})
    assert refused("test", "a") == f"found {count} binaries named a under build-local/out"


@pytest.mark.usefixtures("synced")
def test_the_build_is_searched_once_for_every_binary(
    local: Callable[..., list[str]], tools: SimpleNamespace, monkeypatch: pytest.MonkeyPatch
) -> None:
    tools.serve(targets={"a": {}, "b": {}, "c": {}})
    searched: list[str] = []
    search = Path.rglob

    def count(self: Path, pattern: str) -> Any:
        if self == local_build.OUT:
            searched.append(pattern)
        return search(self, pattern)

    monkeypatch.setattr(Path, "rglob", count)
    local("test", "a", "b", "c")
    assert searched == ["*"]


@pytest.mark.usefixtures("synced")
def test_a_file_that_cannot_be_run_is_no_binary(
    local: Callable[..., list[str]], tools: SimpleNamespace
) -> None:
    tools.serve(targets={"a": {}})
    (local_build.OUT / "notes").mkdir(parents=True)
    (local_build.OUT / "notes/a").write_text("a note")
    assert local("test", "a")[-1] == f"+ {local_build.OUT / 'test/a'}"


@pytest.mark.usefixtures("synced")
@pytest.mark.parametrize(
    "given", ["", " a.sv --top m", " --top m a.sv", " --version", " -h", " -- a.sv"]
)
def test_deltahdl_is_built_and_run_with_the_arguments_given(
    local: Callable[..., list[str]], tools: SimpleNamespace, given: str
) -> None:
    tools.serve(targets={"deltahdl": {"at": ["src"]}})
    assert local("run", *given.split())[-1] == f"+ {local_build.OUT / 'src/deltahdl'}{given}"


def test_an_option_another_command_does_not_have_is_refused(
    refused: Callable[..., str], capsys: pytest.CaptureFixture[str]
) -> None:
    code = refused("sync", "--bad")
    said = capsys.readouterr().err.splitlines()[-1]
    assert (code, said.endswith("error: unrecognized arguments: --bad")) == ("2", True)


def test_the_help_lists_every_command(
    refused: Callable[..., str], capsys: pytest.CaptureFixture[str]
) -> None:
    code = refused("-h")
    assert (code, "{sync,build,test,tidy,run}" in capsys.readouterr().out) == ("0", True)


@pytest.mark.usefixtures("linted")
def test_the_files_changed_since_a_commit_are_linted(
    synced: Path, local: Callable[..., list[str]], tidied: Callable[[], dict[str, list[str]]]
) -> None:
    for name in ("src/a.cpp", NAIVE, "README.md"):
        (synced / name).write_text("int changed;\n")
    (synced / "src/b.h").unlink()
    local("tidy")
    assert tidied() == {"src.yml": ["src/a\\.cpp$", "src/na\u00efve\\.cpp$"]}


@pytest.mark.usefixtures("linted")
@pytest.mark.parametrize("name", ["src/new.h", "src/n\u00e9w.h"])
def test_a_file_git_does_not_know_yet_is_linted_as_well(
    synced: Path, local: Callable[..., list[str]], name: str
) -> None:
    (synced / name).write_text("")
    (synced / "test/src/unit/test_a.cpp").write_text(f'#include "{Path(name).name}"\n')
    assert f"{name} is linted through test/src/unit/test_a.cpp" in local("tidy")


@pytest.mark.usefixtures("linted")
def test_what_changed_is_counted_from_the_commit_given(
    local: Callable[..., list[str]],
    push: Callable[[dict[str, str]], str],
    tidied: Callable[[], dict[str, list[str]]],
) -> None:
    push({"src/a.cpp": "int newer;\n", "lib/cpp/c.cpp": "int newer;\n"})
    local("sync")
    local("tidy", "--since", "HEAD~1")
    assert tidied() == {"src.yml": ["src/a\\.cpp$"], "test_src.yml": ["lib/cpp/c\\.cpp$"]}


@pytest.mark.usefixtures("linted")
@pytest.mark.parametrize(
    ("path", "expected"),
    [
        ("src/a.cpp", {"src.yml": ["src/a\\.cpp$"]}),
        ("src/a.h", {"src.yml": ["src/a\\.cpp$"]}),
        ("src/z.h", {"src.yml": ["src/z\\.cpp$"]}),
        ("src/b.h", {"test_src.yml": ["test/src/unit/test_a\\.cpp$"]}),
        ("lib/cpp/x/c.h", {"test_src.yml": ["lib/cpp/c\\.cpp$"]}),
        ("lib/cpp/x/outer.h", {"test_src.yml": ["test/src/unit/test_a\\.cpp$"]}),
        ("lib/cpp/x/middle.h", {"test_src.yml": ["test/src/unit/test_a\\.cpp$"]}),
        ("lib/cpp/x/inner.h", {"test_src.yml": ["test/src/unit/test_a\\.cpp$"]}),
        ("lib/cpp/x/turn.h", {"test_src.yml": ["test/src/unit/test_a\\.cpp$"]}),
        ("lib/cpp/y/twin.h", {"test_src.yml": ["test/src/unit/test_a\\.cpp$"]}),
    ],
)
def test_a_file_is_linted_through_its_own_unit_or_one_that_includes_it(
    local: Callable[..., list[str]],
    tidied: Callable[[], dict[str, list[str]]],
    path: str,
    expected: dict[str, Any],
) -> None:
    local("tidy", path)
    assert tidied() == expected


@pytest.mark.usefixtures("linted")
@pytest.mark.parametrize(
    ("path", "message"),
    [
        (
            "src/lonely.h",
            "no file with a compile command includes src/lonely.h, so clang-tidy cannot lint it",
        ),
        (
            "src/ring/one.h",
            "no file with a compile command includes src/ring/one.h, so clang-tidy cannot lint it",
        ),
        (
            "lib/cpp/z/twin.h",
            (
                "no file with a compile command includes lib/cpp/z/twin.h, so clang-tidy cannot"
                " lint it"
            ),
        ),
        (
            "src/unbuilt.cpp",
            (
                "src/unbuilt.cpp has no compile command in build-local/lint, so clang-tidy cannot"
                " lint it"
            ),
        ),
        ("test/a.sv", "no .cpp or .h file of src/, test/ or lib/cpp/ to lint"),
    ],
)
def test_what_cannot_be_linted_is_refused(
    refused: Callable[..., str], path: str, message: str
) -> None:
    assert refused("tidy", path) == message


@pytest.mark.usefixtures("linted")
@pytest.mark.parametrize(
    ("paths", "expected"),
    [
        (["src/a.h", "lib/cpp/x/c.h"], ["lib/cpp/x/c.h", "src/a.h"]),
        (["src/simulator/vpi_user.h"], []),
        (["test/src/helpers.h"], []),
        (["src/a.cpp"], []),
    ],
)
def test_the_includes_of_each_header_ci_checks_are_checked(
    local: Callable[..., list[str]], tools: SimpleNamespace, paths: list[str], expected: list[str]
) -> None:
    local("tidy", *paths)
    assert (
        sorted(
            call[-1].split("/tree/", 1)[1]
            for call in tools.calls()
            if "clang-include-cleaner" in call
        )
        == expected
    )


@pytest.mark.usefixtures("linted")
def test_a_header_is_checked_with_the_flags_of_a_test(
    synced: Path, local: Callable[..., list[str]]
) -> None:
    local("tidy", "src/a.h")
    header = str(synced / "src/a.h")
    assert json.loads((local_build.LINT / "headers/compile_commands.json").read_text()) == [{
        "directory": "/lint",
        "file": header,
        "command": f"clang++ -I{synced}/src -x c++ -c {header}",
    }]


@pytest.mark.parametrize(
    ("command", "message"),
    [
        (
            None,
            (
                "build-local/lint holds no compile command of a test, whose flags CI checks each"
                " header with"
            ),
        ),
        ("clang++ -c a.cpp", "the compile command does not end in -o and -c: clang++ -c a.cpp"),
    ],
)
def test_a_header_is_not_checked_with_flags_that_are_not_a_tests(
    linted: Callable[..., None],
    synced: Path,
    refused: Callable[..., str],
    command: str | None,
    message: str,
) -> None:
    tests = (
        [{"directory": "/lint", "file": str(synced / UNITS[2]), "command": command}]
        if command
        else []
    )
    linted(units=[{"directory": "/lint", "file": str(synced / UNITS[0]), "command": ""}, *tests])
    assert refused("tidy", "src/a.h") == message


@pytest.mark.parametrize(
    ("given", "message"),
    [
        ({"tidy": {"src.yml": 1}}, "clang-tidy reported findings under etc/clang_tidy/src.yml"),
        (
            {"includes": {"a.h": ["- <span> @Line:1", 0]}},
            "clang-include-cleaner would change the includes of src/a.h",
        ),
        (
            {"includes": {"a.h": ["", 1]}},
            "clang-include-cleaner would change the includes of src/a.h",
        ),
        (
            {
                "tidy": {"src.yml": 1, "test_src.yml": 1},
                "includes": {"a.h": ["- <span>", 0], "c.h": ["- <span>", 0]},
            },
            (
                "clang-tidy reported findings under etc/clang_tidy/src.yml; clang-tidy reported"
                " findings under etc/clang_tidy/test_src.yml; clang-include-cleaner would change"
                " the includes of lib/cpp/x/c.h, src/a.h"
            ),
        ),
    ],
)
def test_whatever_the_linters_find_fails(
    linted: Callable[..., None], refused: Callable[..., str], given: dict[str, Any], message: str
) -> None:
    linted(**given)
    assert refused("tidy", "src/a.h", "lib/cpp/x/c.h") == message


@pytest.mark.usefixtures("linted")
def test_files_with_nothing_wrong_pass(local: Callable[..., list[str]]) -> None:
    assert (
        local("tidy", "src/a.h", "src/a.cpp")[-1]
        == "clang-tidy found nothing in 1 file(s), and clang-include-cleaner nothing in 1 header(s)"
    )


@pytest.mark.usefixtures("linted")
def test_the_linters_are_the_ones_ci_would_use(local: Callable[..., list[str]]) -> None:
    assert "linting with UBUNTU 26.04, GXX g++-15, LLVM_MAJOR 23, LLVM_VERSION 1:23.1.2~1" in local(
        "tidy", "src/a.cpp"
    )


@pytest.mark.usefixtures("linted")
def test_the_lint_image_is_built_and_used_as_ci_has_it(
    synced: Path, local: Callable[..., list[str]], tools: SimpleNamespace
) -> None:
    local("tidy", "src/a.cpp")
    root, lint, dockerfile = (
        str(local_build.ROOT),
        str(local_build.LINT),
        local_build.LINT_DOCKERFILE,
    )
    amd64 = ["--platform", "linux/amd64"]
    values = [
        "--build-arg",
        "UBUNTU=26.04",
        "--build-arg",
        "GXX=g++-15",
        "--build-arg",
        "LLVM_MAJOR=23",
    ]
    build = ["docker", "build", "--pull", "--progress=plain", *amd64, "--target"]
    inside = [
        "docker",
        "run",
        "--rm",
        "--init",
        *amd64,
        "-v",
        f"{root}:{root}",
        "-w",
        str(synced),
        "-e",
        "DELTAHDL_GOOGLETEST_URL",
        "deltahdl-lint:lint",
    ]
    script = (
        "apt-get update -o Dir::Etc::sourcelist=/etc/apt/sources.list.d/llvm.list -o"
        ' Dir::Etc::sourceparts=- >&2 && apt-cache policy "$1"'
    )
    assert tools.calls() == [
        ["docker", "info", "--format", "{{.NCPU}} {{.MemTotal}}"],
        [
            *build,
            "base",
            *values,
            "-t",
            "deltahdl-lint:base",
            "-f",
            str(dockerfile),
            str(dockerfile.parent),
        ],
        [
            "docker",
            "run",
            "--rm",
            *amd64,
            "deltahdl-lint:base",
            "sh",
            "-c",
            script,
            "sh",
            "clang-tidy-23",
        ],
        [
            *build,
            "lint",
            *values,
            "--build-arg",
            "LLVM_VERSION=1:23.1.2~1",
            "-t",
            "deltahdl-lint:lint",
            "-f",
            str(dockerfile),
            str(dockerfile.parent),
        ],
        ["docker", "image", "prune", "--force", "--filter", "label=deltahdl-lint=image"],
        [
            *inside,
            "cmake",
            "--fresh",
            "-S",
            str(synced),
            "-B",
            lint,
            "-G",
            "Ninja",
            "-DCMAKE_CXX_COMPILER=clang++",
        ],
        [
            *inside,
            "run-clang-tidy",
            "-p",
            lint,
            "-j",
            "4",
            f"-config-file={synced}/etc/clang_tidy/src.yml",
            "-extra-arg=-ferror-limit=0",
            "-extra-arg=-w",
            "-warnings-as-errors=*",
            "-quiet",
            re.escape(str((synced / "src/a.cpp").resolve())) + "$",
        ],
    ]


@pytest.mark.usefixtures("linted")
def test_the_lint_build_fetches_the_same_googletest(local: Callable[..., list[str]]) -> None:
    assert f"googletest from {GOOGLETEST}" in local("tidy", "src/a.cpp")


@pytest.mark.usefixtures("linted")
def test_the_lint_image_is_given_every_value_its_dockerfile_asks_for(
    local: Callable[..., list[str]], tools: SimpleNamespace
) -> None:
    local("tidy", "src/a.cpp")
    built = [call for call in tools.calls() if call[:2] == ["docker", "build"]][-1]
    given = {
        built[at + 1].split("=", 1)[0] for at, word in enumerate(built) if word == "--build-arg"
    }
    assert given == set(re.findall(r"^ARG (\w+)$", local_build.LINT_DOCKERFILE.read_text(), re.M))


def test_the_program_explains_itself(run_script: Callable[..., SimpleNamespace]) -> None:
    result = run_script("local_build.py", "--help")
    assert (result.code, local_build.USAGE.strip() in "\n".join(result.out)) == (0, True)
