import json
import os
import subprocess
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

import local_build

URL = "DELTAHDL_GOOGLETEST_URL"


def named(version: str, label: str = "ubuntu-latest") -> str:
    return f"| Ubuntu {version}<br>![badge](https://example.com) | x64 | `{label}` |\n"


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
def test_as_many_targets_as_a_call_may_have_are_taken_once_each(more: list[str]) -> None:
    names = [f"test_{number}" for number in range(local_build.MOST_TARGETS)]
    assert local_build.single_targets([*names, *more]) == names


def test_more_targets_than_a_call_may_have_are_left_to_ci(refusal: Callable[..., str]) -> None:
    names = [f"test_{number}" for number in range(local_build.MOST_TARGETS + 1)]
    assert refusal(local_build.single_targets, names) == (
        "61 targets are more than the 60 a call may build on this machine; name those the change"
        " touches, and CI builds and tests the rest"
    )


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


@pytest.mark.parametrize(
    ("docker", "jobs"),
    [
        ("8 4000000000\n", 4),
        ("2 64000000000", 2),
        ("8 3999999999", 3),
        ("8 500000000", 1),
        ("1 1000000000", 1),
    ],
)
def test_as_much_is_linted_at_a_time_as_docker_has_cores_and_memory_for(
    answer: Callable[..., list[list[str]]], docker: str, jobs: int
) -> None:
    answer(docker)
    assert local_build.lint_jobs() == jobs


@pytest.mark.parametrize("docker", ["0 0", "0 4000000000", "8 0"])
def test_docker_that_is_not_running_is_reported(
    answer: Callable[..., list[list[str]]], refusal: Callable[..., str], docker: str
) -> None:
    answer(docker)
    assert refusal(local_build.lint_jobs).endswith(
        "so it is not running; start it with: docker desktop start"
    )


def test_the_ubuntu_release_is_the_one_ci_runs_on(answer: Callable[..., list[list[str]]]) -> None:
    answer(
        named("26.04 Arm64", "ubuntu-26.04-arm") + named("24.04", "ubuntu-24.04") + named("26.04")
    )
    assert local_build.runner_ubuntu() == "26.04"


@pytest.mark.parametrize(
    ("readme", "count"), [(named("24.04", "ubuntu-24.04"), 0), (named("24.04") + named("26.04"), 2)]
)
def test_a_readme_that_names_no_single_release_is_refused(
    answer: Callable[..., list[list[str]]], refusal: Callable[..., str], readme: str, count: int
) -> None:
    answer(readme)
    assert (
        refusal(local_build.runner_ubuntu)
        == f"the README of actions/runner-images names {count} Ubuntu releases as ubuntu-latest,"
        " not one"
    )


def test_the_newest_compiler_of_the_runner_is_taken_by_number(
    answer: Callable[..., list[list[str]]],
) -> None:
    asked = answer(json.dumps({"gcc": {"versions": ["g++-9", "g++-15", "g++-14"]}}))
    assert (local_build.runner_gxx("26.04"), "toolset-2604.json" in asked[0][2]) == ("g++-15", True)


def test_the_llvm_build_is_the_one_the_server_would_install(
    answer: Callable[..., list[list[str]]],
) -> None:
    answer("clang-tidy-23:\n  Installed: (none)\n  Candidate: 1:23.1.2~++2026\n  Version table:\n")
    assert local_build.served_llvm("23") == "1:23.1.2~++2026"


@pytest.mark.parametrize(
    "policy", ["clang-tidy-23:\n  Candidate: (none)\n", "N: Unable to locate package"]
)
def test_an_llvm_the_server_does_not_have_is_reported(
    answer: Callable[..., list[list[str]]], refusal: Callable[..., str], policy: str
) -> None:
    answer(policy)
    assert refusal(local_build.served_llvm, "23").startswith(
        "apt.llvm.org serves no clang-tidy-23 for this Ubuntu: "
    )


def test_a_release_without_a_major_version_is_refused(
    monkeypatch: pytest.MonkeyPatch, refusal: Callable[..., str]
) -> None:
    monkeypatch.setattr(local_build, "runner_ubuntu", lambda: "26.04")
    monkeypatch.setattr(local_build, "latest_release", lambda repository: "v23")
    assert (
        refusal(local_build.build_lint_image)
        == "LLVM's latest release is tagged v23, which names no major version"
    )


def test_the_lint_container_sees_the_build_folder_under_its_own_path() -> None:
    root = str(local_build.ROOT)
    words = [str(word) for word in local_build.in_lint_image("cmake", "-B")]
    assert (
        (words[words.index("-v") + 1], words[-3:])
        == (f"{root}:{root}", ["deltahdl-lint:lint", "cmake", "-B"])
    )
