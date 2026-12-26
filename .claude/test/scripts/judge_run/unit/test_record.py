import json
from collections.abc import Callable
from dataclasses import replace
from pathlib import Path

import pytest

import job_logs
import judge_run

OLD, NEW = "a" * 40, "b" * 40
UNIT = judge_run.TIERS[0]
LINE = "line {} of Area(int) is reached by no unit test"
CHARGED = job_logs.Gap(UNIT, LINE.format(2), "Area(int)", "src/a.cpp", 2, OLD, OLD)
LEFT_OUT = replace(CHARGED, said="the unit export leaves out Area(int), which", line=None)

FAILED = job_logs.Failure("ci", "a-job", "Suite.Case", "the test failed in a-job", OLD)


@pytest.fixture(name="git_prints")
def fixture_git_prints(monkeypatch: pytest.MonkeyPatch) -> Callable[..., list[list[str]]]:
    def serve(renames: str = "", diff: str = "") -> list[list[str]]:
        asked: list[list[str]] = []

        def answer(arguments: list[str]) -> str:
            asked.append(arguments[1:])
            return renames if "--name-status" in arguments else diff

        monkeypatch.setattr(judge_run, "run", answer)
        return asked

    return serve


@pytest.fixture(name="held")
def fixture_held(
    git_prints: Callable[..., list[list[str]]], monkeypatch: pytest.MonkeyPatch
) -> Callable[..., job_logs.Gap | None]:
    def ask(
        *reports: job_logs.Report,
        gap: job_logs.Gap = CHARGED,
        renames: str = "",
        diff: str = "",
    ) -> job_logs.Gap | None:
        git_prints(renames, diff)
        monkeypatch.setattr(judge_run, "added_lines", lambda diff: ({}, {}))
        return judge_run.still_reported(judge_run.Push(NEW, OLD), gap, reports)

    return ask


def test_a_line_is_followed_through_the_two_versions_of_its_own_file(
    git_prints: Callable[..., list[list[str]]],
) -> None:
    asked = git_prints("R090\0src/a.cpp\0src/b.cpp\0")
    judge_run.place_at(CHARGED, NEW)
    assert asked == [
        ["diff", "-z", "--name-status", "--find-renames", OLD, NEW],
        ["diff", "-U0", f"{OLD}:src/a.cpp", f"{NEW}:src/b.cpp"],
    ]


@pytest.mark.parametrize(
    ("said", "line", "path", "open_still"),
    [
        (LINE.format(2), 2, "src/a.cpp", True),
        (LINE.format(2), 2, "src/b.cpp", False),
        (LINE.format(3), 3, "src/a.cpp", False),
        (
            "the condition at 2:3 in Area(int) is never true under the unit tests",
            2,
            "src/a.cpp",
            False,
        ),
        (LEFT_OUT.said, None, "src/a.cpp", False),
    ],
)
def test_a_gap_is_still_open_when_the_gate_reports_the_same_thing_at_its_line(
    held: Callable[..., job_logs.Gap | None],
    said: str,
    line: int | None,
    path: str,
    open_still: bool,
) -> None:
    assert (held(job_logs.Report(said, "Area(int)", line, path)) is not None) is open_still


def test_a_gap_is_still_open_when_its_function_takes_other_parameters_now(
    held: Callable[..., job_logs.Gap | None],
) -> None:
    said = "line 2 of Area(int, int) is reached by no unit test"
    assert held(job_logs.Report(said, "Area(int, int)", 2, "src/a.cpp")) == replace(
        CHARGED, said=said, function="Area(int, int)", sha=NEW
    )


@pytest.mark.parametrize(
    ("before", "now"),
    [
        ("true under", "true under"),
        ("true under", "false under"),
        ("false under", "true under"),
    ],
)
def test_the_two_sides_of_a_condition_are_gaps_of_their_own(
    held: Callable[..., job_logs.Gap | None], before: str, now: str
) -> None:
    said = "the condition at 2:3 in Area(int) is never {} the unit tests"
    gap = job_logs.Gap(UNIT, said.format(before), "Area(int)", "src/a.cpp", 2, OLD, OLD)
    report = job_logs.Report(said.format(now), "Area(int)", 2, "src/a.cpp")
    assert (held(report, gap=gap) is not None) is (before == now)


def test_a_gap_whose_line_moved_is_kept_where_it_stands_now(
    held: Callable[..., job_logs.Gap | None],
) -> None:
    report = job_logs.Report(LINE.format(4), "Area(int)", 4, "src/a.cpp")
    assert held(report, diff="@@ -0,0 +1,2 @@\n+a\n+b\n") == job_logs.Gap(
        UNIT, LINE.format(4), "Area(int)", "src/a.cpp", 4, NEW, OLD
    )


@pytest.mark.parametrize("gone", [
    {"renames": "D\0src/a.cpp\0"}, {"diff": "@@ -2 +2 @@\n-  return a;\n+  return 1;\n"},
])
def test_a_gap_whose_line_is_gone_is_not_held(
    held: Callable[..., job_logs.Gap | None], gone: dict[str, str]
) -> None:
    report = job_logs.Report(LINE.format(2), "Area(int)", 2, "src/a.cpp")
    assert held(report, **gone) is None


@pytest.mark.parametrize(
    ("function", "path", "open_still"),
    [
        ("Area(int)", "src/a.cpp", True),
        ("Size()", "src/a.cpp", False),
        ("Area(int)", "src/b.cpp", False),
    ],
)
def test_a_function_left_out_is_still_open_while_the_gate_names_it_in_its_file(
    held: Callable[..., job_logs.Gap | None], function: str, path: str, open_still: bool
) -> None:
    said = f"the unit export leaves out {function}, which"
    report = job_logs.Report(said, function, None, path)
    assert (held(report, gap=LEFT_OUT) is not None) is open_still


@pytest.mark.parametrize(
    ("renames", "path"),
    [("D\0src/a.cpp\0", None), ("R090\0src/a.cpp\0src/b.cpp\0", "src/b.cpp")],
)
def test_a_function_left_out_is_followed_to_the_file_it_is_in_now(
    held: Callable[..., job_logs.Gap | None], renames: str, path: str | None
) -> None:
    report = job_logs.Report(LEFT_OUT.said, "Area(int)", None, "src/b.cpp")
    found = held(report, gap=LEFT_OUT, renames=renames)
    assert (found.path if found else None) == path


def test_a_gap_recorded_without_its_file_is_given_the_file_the_gate_names(
    held: Callable[..., job_logs.Gap | None],
) -> None:
    report = job_logs.Report(LEFT_OUT.said, "Area(int)", None, "src/b.cpp")
    assert held(report, gap=replace(LEFT_OUT, path=None)) == replace(
        LEFT_OUT, path="src/b.cpp", sha=NEW
    )


def test_what_is_recorded_is_read_back(tmp_path: Path) -> None:
    record = judge_run.Record(NEW, [FAILED], [CHARGED, LEFT_OUT])
    judge_run.write_record(tmp_path / "record.json", record)
    assert judge_run.read_record(tmp_path / "record.json") == record


def test_the_hook_finds_the_name_of_every_failure_in_a_record(tmp_path: Path) -> None:
    gap = replace(CHARGED, function="int delta::Box::Area<int>(int) const")
    judge_run.write_record(tmp_path / "record.json", judge_run.Record(NEW, [FAILED], [gap]))
    held = json.loads((tmp_path / "record.json").read_text())
    assert [
        {key: entry[key] for key in ("name", "said", "charged")}
        for entry in held["failures"] + held["gaps"]
    ] == [
        {"name": "Suite.Case", "said": "the test failed in a-job", "charged": OLD},
        {"name": "delta::Box::Area", "said": LINE.format(2), "charged": OLD},
    ]


def test_nothing_is_left_beside_a_record_once_it_is_written(tmp_path: Path) -> None:
    judge_run.write_record(tmp_path / "record.json", judge_run.Record(NEW))
    assert [path.name for path in tmp_path.iterdir()] == ["record.json"]


def test_before_the_first_verdict_nothing_is_held(tmp_path: Path) -> None:
    assert judge_run.read_record(tmp_path / "record.json") == judge_run.Record(None, [], [])


@pytest.mark.parametrize("text", [
    "", "{", "[]", "{}", '{"sha": null}', '{"sha": null, "gaps": []}',
    '{"sha": null, "failures": []}', '{"sha": null, "failures": [], "gaps": null}',
    '{"sha": null, "failures": [], "gaps": [{"gate": "a"}]}',
    '{"sha": null, "failures": [], "gaps": ["a"]}',
    '{"sha": null, "failures": [{"job": "a"}], "gaps": []}',
    '{"sha": null, "failures": ["a"], "gaps": []}',
])
def test_a_record_that_cannot_be_read_raises(tmp_path: Path, text: str) -> None:
    (tmp_path / "record.json").write_text(text)
    with pytest.raises(RuntimeError, match="record.json, the record of .* cannot be read"):
        judge_run.read_record(tmp_path / "record.json")


def test_a_record_that_cannot_be_opened_raises(tmp_path: Path) -> None:
    (tmp_path / "record.json").mkdir()
    with pytest.raises(RuntimeError, match="cannot be read .*Is a directory"):
        judge_run.read_record(tmp_path / "record.json")
