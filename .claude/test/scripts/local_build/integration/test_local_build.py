import json
import os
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
    NAIVE: "int N();\n",
    "src/a.h": "#include <span>\n",
    "src/same.h": "",
    "lib/cpp/x/c.h": "int C();\n",
    "test/src/same.h": "",
}
pytestmark = pytest.mark.usefixtures("tools")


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
        "LOGS": root / "logs",
        "CXX": "a-clang++",
        "CC": "a-clang",
        "SANITIZERS": "OFF",
        "JOBS": "3",
    }
    for name, value in places.items():
        monkeypatch.setattr(local_build, name, value)
    monkeypatch.setattr(local_build.git, "__kwdefaults__", {"cwd": repository})
    monkeypatch.setattr(local_build, "linker", lambda: ["-DA_LINKER"])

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


@pytest.mark.parametrize("arguments", [["build", "a"], ["test", "a"], ["run"]])
def test_nothing_is_built_before_a_sync(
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
            "-DA_LINKER",
        ],
        ["cmake", "--build", out, "--parallel", "3", "--target", "a", "b"],
    ]


def test_a_later_build_keeps_what_was_built(
    synced: Path, local: Callable[..., list[str]], tools: SimpleNamespace
) -> None:
    tools.serve(targets={"a": {}})
    for _ in range(2):
        local("build", "a")
    assert tools.calls()[2] == [
        "cmake", "-S", str(synced), "-B", str(local_build.OUT), "-DA_LINKER"
    ]


def test_a_later_build_knows_the_compiler_by_its_place(
    synced: Path,
    local: Callable[..., list[str]],
    tools: SimpleNamespace,
    program: Callable[[str, str], Path],
) -> None:
    tools.serve(targets={"a": {}})
    compiler = program("a-clang++", "")
    for _ in range(2):
        local("build", "a")
    assert (f"-DCMAKE_CXX_COMPILER={compiler}" in tools.calls()[0], tools.calls()[2]) == (
        True, ["cmake", "-S", str(synced), "-B", str(local_build.OUT), "-DA_LINKER"]
    )


@pytest.mark.usefixtures("synced")
def test_a_build_started_afresh_keeps_the_folder_itself(
    local: Callable[..., list[str]], tools: SimpleNamespace
) -> None:
    tools.serve(targets={"a": {}})
    (local_build.OUT / "src").mkdir(parents=True)
    (local_build.OUT / "src/old").write_text("")
    (local_build.OUT / "link").symlink_to(local_build.TREE)
    (local_build.OUT / "CMakeCache.txt").write_text("CMAKE_CXX_COMPILER:PATH=g++\n")
    before = local_build.OUT.stat().st_ino
    local("build", "a")
    left = {path.name for path in local_build.OUT.iterdir()}
    assert (local_build.OUT.stat().st_ino, left, (local_build.TREE / "src/a.h").exists()) == (
        before, {"CMakeCache.txt", "test"}, True
    )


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
@pytest.mark.parametrize(("room", "kept"), [(0, True), (-1, False)])
def test_a_build_that_grew_past_its_limit_is_emptied(
    local: Callable[..., list[str]],
    tools: SimpleNamespace,
    monkeypatch: pytest.MonkeyPatch,
    room: int,
    kept: bool,
) -> None:
    tools.serve(targets={"a": {}})
    local("build", "a")
    (local_build.OUT / "test/old").write_bytes(b"x" * 1000)
    monkeypatch.setattr(local_build, "LIMIT", local_build.held(local_build.OUT) + room)
    said = any("emptying it" in line for line in local("build", "a"))
    assert (said, (local_build.OUT / "test/old").exists(), "-G" in tools.calls()[2]) == (
        not kept, kept, not kept
    )


@pytest.mark.usefixtures("synced")
def test_make_is_used_where_there_is_no_ninja(
    local: Callable[..., list[str]], tools: SimpleNamespace, monkeypatch: pytest.MonkeyPatch
) -> None:
    tools.serve(targets={"a": {}})
    monkeypatch.setattr(shutil, "which", {"cmake": "/usr/bin/cmake"}.get)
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

    monkeypatch.setattr(local_build, "held", lambda _: 0)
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


@pytest.fixture(name="docker")
def fixture_docker(
    monkeypatch: pytest.MonkeyPatch, program: Callable[[str, str], Path], tmp_path: Path
) -> Callable[..., list[list[str]]]:
    log = tmp_path / "docker.log"
    log.touch()

    def serve(**codes: int) -> list[list[str]]:
        program(
            "docker",
            f"with open({str(log)!r}, 'a') as log:\n"
            "    log.write(json.dumps(sys.argv[1:]) + '\\n')\n"
            f"sys.exit({codes!r}.get(sys.argv[1], 0))",
        )
        return [json.loads(line) for line in log.read_text().splitlines()]

    serve()
    monkeypatch.setattr(local_build, "built_here", lambda: False)
    return serve


@pytest.mark.usefixtures("synced")
@pytest.mark.parametrize(
    "arguments",
    [["build", "a", "b"], ["test", "a", "--filter", "A.*"], ["run", "a.sv", "--top", "m"]],
)
def test_without_cmake_the_command_is_handed_to_the_container(
    refused: Callable[..., str],
    docker: Callable[..., list[list[str]]],
    repository: Path,
    arguments: list[str],
) -> None:
    refused(*arguments)
    assert docker() == [
        [
            "build",
            "--build-arg",
            "LLVM_MAJOR=23",
            "--tag",
            "deltahdl-tools",
            str(local_build.CONTAINER),
        ],
        [
            "run",
            "--rm",
            "--init",
            "--user",
            f"{os.getuid()}:{os.getgid()}",
            "--volume",
            f"{repository}:{repository}",
            "--workdir",
            str(repository),
            "--env",
            "DELTAHDL_GOOGLETEST_URL",
            "--env",
            "DELTAHDL_LOCAL_CC",
            "--env",
            "DELTAHDL_LOCAL_CXX",
            "--env",
            "DELTAHDL_LOCAL_SANITIZERS",
            "deltahdl-tools",
            "python3",
            str(Path(local_build.__file__).resolve()),
            *arguments,
        ],
    ]


@pytest.mark.usefixtures("synced")
@pytest.mark.parametrize("code", [0, 3])
def test_the_command_ends_as_its_work_in_the_container_did(
    refused: Callable[..., str], docker: Callable[..., list[list[str]]], code: int
) -> None:
    docker(run=code)
    assert refused("test", "a") == str(code)


@pytest.mark.usefixtures("synced")
def test_nothing_is_run_in_an_image_that_could_not_be_made(
    refused: Callable[..., str], docker: Callable[..., list[list[str]]]
) -> None:
    docker(build=1)
    said = refused("test", "a")
    assert (said.startswith("command failed with exit code 1: docker build"), len(docker())) == (
        True, 1
    )


@pytest.mark.usefixtures("synced")
def test_no_container_is_started_for_a_name_that_may_stand_for_every_target(
    refused: Callable[..., str], docker: Callable[..., list[list[str]]]
) -> None:
    said = refused("test", "a", "all")
    assert (said.partition(";")[0], docker()) == ("all may stand for every target", [])


def test_no_container_is_started_before_a_sync(
    refused: Callable[..., str], docker: Callable[..., list[list[str]]]
) -> None:
    said = refused("build", "a")
    assert (said, docker()) == ("build-local/tree does not exist yet: run sync first", [])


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
    assert (code, "{sync,build,test,run}" in capsys.readouterr().out) == ("0", True)


def test_there_is_no_command_that_lints(
    refused: Callable[..., str], capsys: pytest.CaptureFixture[str]
) -> None:
    code = refused("tidy")
    assert (code, "invalid choice: 'tidy'" in capsys.readouterr().err) == ("2", True)


def test_the_program_explains_itself(run_script: Callable[..., SimpleNamespace]) -> None:
    result = run_script("local_build.py", "--help")
    assert (result.code, local_build.USAGE.strip() in "\n".join(result.out)) == (0, True)
