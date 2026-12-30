import os
import shutil
import subprocess
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

import local_build

URL = "DELTAHDL_GOOGLETEST_URL"


@pytest.fixture(name="answer")
def fixture_answer(monkeypatch: pytest.MonkeyPatch) -> Callable[..., list[list[str]]]:
    def serve(*texts: str) -> list[list[str]]:
        asked: list[list[str]] = []
        left = list(texts)

        def give(cmd: list[str], _purpose: str) -> str:
            asked.append(cmd)
            return left.pop(0)

        monkeypatch.setattr(local_build, "output_of", give)
        return asked

    return serve


@pytest.fixture(name="finished")
def fixture_finished(
    monkeypatch: pytest.MonkeyPatch,
) -> Callable[..., list[tuple[list[str], dict[str, Any]]]]:
    def serve(
        code: int = 0, out: str = "", err: str = ""
    ) -> list[tuple[list[str], dict[str, Any]]]:
        calls: list[tuple[list[str], dict[str, Any]]] = []

        def answer(cmd: list[str], **options: Any) -> subprocess.CompletedProcess[str]:
            calls.append((cmd, options))
            return subprocess.CompletedProcess(cmd, code, out, err)

        monkeypatch.setattr(subprocess, "run", answer)
        return calls

    return serve


@pytest.fixture(name="refusal")
def fixture_refusal() -> Callable[..., str]:
    def ask(function: Callable[..., Any], *arguments: Any) -> str:
        with pytest.raises(SystemExit) as stop:
            function(*arguments)
        return str(stop.value.code)

    return ask


def test_a_command_is_shown_and_run_where_it_is_told_to(
    finished: Callable[..., list[tuple[list[str], dict[str, Any]]]],
    capsys: pytest.CaptureFixture[str],
) -> None:
    calls = finished()
    local_build.run(["cmake", Path("b")], cwd=Path("a"))
    assert (
        (capsys.readouterr().out, calls)
        == ("+ cmake b\n", [(["cmake", "b"], {"cwd": Path("a"), "check": False})])
    )


def test_a_command_that_fails_stops_the_program(
    finished: Callable[..., list[tuple[list[str], dict[str, Any]]]], refusal: Callable[..., str]
) -> None:
    finished(3)
    assert (
        refusal(local_build.run, ["cmake", "--build"])
        == "command failed with exit code 3: cmake --build"
    )


def test_what_a_command_printed_is_given_back(
    finished: Callable[..., list[tuple[list[str], dict[str, Any]]]],
) -> None:
    finished(out="a\n")
    assert local_build.output_of(["gh"], "ask") == "a\n"


@pytest.mark.parametrize(("code", "out"), [(1, ""), (1, "a"), (0, ""), (0, " \n")])
def test_a_command_that_fails_or_prints_nothing_is_no_answer(
    finished: Callable[..., list[tuple[list[str], dict[str, Any]]]],
    refusal: Callable[..., str],
    code: int,
    out: str,
) -> None:
    finished(code, out, "why\n")
    assert (
        refusal(local_build.output_of, ["gh", Path("a")], "ask it")
        == f"could not ask it: gh a exited with code {code}: why"
    )


@pytest.mark.parametrize("more", [["test_0"], []])
def test_any_number_of_targets_is_taken_once_each(more: list[str]) -> None:
    names = [f"test_{number}" for number in range(3000)]
    assert local_build.single_targets([*names, *more]) == names


@pytest.mark.parametrize(
    "name",
    [
        "all",
        "install",
        "test",
        "Experimental",
        "NightlyBuild",
        "ContinuousTest",
        "src/all",
        "test/src/unit/all",
        "install/strip",
        "../test_a",
    ],
)
def test_a_name_that_may_stand_for_every_target_is_refused(
    refusal: Callable[..., str], name: str
) -> None:
    assert refusal(local_build.single_targets, ["test_a", name]) == (
        f"{name} may stand for every target; name single ones, such as deltahdl or"
        " test_simulator_subclause_07_04_04d"
    )


def test_the_latest_release_is_asked_of_github(answer: Callable[..., list[list[str]]]) -> None:
    asked = answer("v1.17.0\n")
    assert (
        (local_build.latest_release("a/b"), asked)
        == ("v1.17.0", [["gh", "api", "repos/a/b/releases/latest", "--jq", ".tag_name"]])
    )


@pytest.mark.parametrize("release", ["main", "llvmorg-", "llvmorg-next.1"])
def test_an_llvm_release_without_a_number_makes_no_image(
    answer: Callable[..., list[list[str]]], refusal: Callable[..., str], release: str
) -> None:
    answer(f"{release}\n")
    assert refusal(local_build.make_image) == (
        f"the latest release of llvm/llvm-project, {release}, names no major version"
    )


@pytest.mark.parametrize(("place", "expected"), [("/usr/bin/cmake", True), (None, False)])
def test_the_work_is_done_here_only_where_cmake_is_installed(
    monkeypatch: pytest.MonkeyPatch, place: str | None, expected: bool
) -> None:
    monkeypatch.setattr(shutil, "which", {"cmake": place}.get)
    assert local_build.built_here() is expected


@pytest.mark.parametrize(
    ("place", "options"), [("/usr/bin/ld.lld", ["-DCMAKE_LINKER_TYPE=LLD"]), (None, [])]
)
def test_lld_links_where_it_is_installed(
    monkeypatch: pytest.MonkeyPatch, place: str | None, options: list[str]
) -> None:
    monkeypatch.setattr(shutil, "which", {"ld.lld": place}.get)
    assert local_build.linker() == options


@pytest.mark.parametrize(
    ("given", "expected"),
    [
        (None, "https://github.com/google/googletest/archive/refs/tags/v1.17.0.tar.gz"),
        ("https://example.com/a.tar.gz", "https://example.com/a.tar.gz"),
    ],
)
def test_googletest_comes_from_its_latest_release_unless_one_is_named(
    answer: Callable[..., list[list[str]]],
    monkeypatch: pytest.MonkeyPatch,
    given: str | None,
    expected: str,
) -> None:
    answer("v1.17.0\n")
    monkeypatch.setenv(URL, given or "")
    if given is None:
        monkeypatch.delenv(URL)
    local_build.resolve_googletest()
    assert os.environ[URL] == expected
