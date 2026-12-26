import json
from pathlib import Path

import pytest

import red_runs

SHA = "a" * 40


def test_no_record_holds_no_failure(tmp_path: Path) -> None:
    assert red_runs.failures(tmp_path / "judge_run.json") == []


def test_every_failure_that_stops_a_push_is_read(tmp_path: Path) -> None:
    failure = {"job": "a-job", "name": "Suite.Case", "said": "it failed", "charged": SHA}
    gap = {"gate": "a-gate", "name": "delta::Map<int,  char>::At", "said": "a\ngap", "charged": SHA}
    stops = [
        {"name": "Suite.Case", "said": "it failed", "charged": SHA},
        {"name": "delta::Map<int,  char>::At", "said": "a\ngap", "charged": SHA},
    ]
    path = tmp_path / "judge_run.json"
    path.write_text(
        json.dumps({"sha": SHA, "failures": [failure, failure], "gaps": [gap], "stops": stops})
    )
    assert red_runs.failures(path) == [
        {"name": "Suite.Case", "said": "it failed", "charged": SHA},
        {"name": "delta::Map<int, char>::At", "said": "a gap", "charged": SHA},
    ]


@pytest.mark.parametrize(
    ("skipped", "held", "told"),
    [
        ((), ["Suite.Case", "delta::Area", "delta::Edge"], ""),
        (("later",), ["Suite.Case", "delta::Area", "delta::Edge"], ""),
        (("needs decision",), ["Suite.Case"], "delta::Area (#5, #6), delta::Edge (#5)"),
        (("needs decision", "§7"), ["Suite.Case"], "delta::Area (#5, #6), delta::Edge (#5)"),
    ],
)
def test_a_failure_is_left_out_only_for_a_skipped_label_of_an_issue_it_waits_on(
    tmp_path: Path, skipped: tuple[str, ...], held: list[str], told: str
) -> None:
    decision = ["needs decision", "§7"]
    waits = {"Suite.Case": {}, "delta::Area": {"#6": decision, "#5": decision}, "delta::Edge": {
        "#5": decision, "#7": ["§8"]
    }}
    path = tmp_path / "judge_run.json"
    path.write_text(json.dumps({"stops": [
        {"name": name, "said": "it failed", "charged": SHA, "waits": by}
        for name, by in waits.items()
    ]}))
    left = [failure["name"] for failure in red_runs.failures(path, frozenset(skipped))]
    said = red_runs.left_out(path, frozenset(skipped))
    assert (left, said.partition("each waits on: ")[2]) == (held, f"{told}." if told else "")


@pytest.mark.parametrize(
    ("name", "said", "outside"),
    [
        ("delta::Area", "assert-coverage-unit-tests: line 3 of delta::Area", False),
        ("delta::Area", "assert-coverage-integration-tests: line 3 of delta::Area", False),
        ("assert-coverage-unit-tests", "it measured nothing", False),
        ("assert-coverage-integration-tests", "it measured nothing", False),
        ("delta::Area", "assert-coverage-e2e-tests: line 3 of delta::Area", True),
        ("assert-coverage-e2e-tests", "it measured nothing", True),
        ("Suite.Case", "the test failed in a-job", True),
        ("lint", "the job failed in deltahdl", True),
    ],
)
def test_only_the_unit_and_integration_coverage_gates_may_fail_in_a_green_run(
    name: str, said: str, outside: bool
) -> None:
    held = [{"name": name, "said": said, "charged": SHA}]
    assert red_runs.outside_the_gates(held) == (held if outside else [])


@pytest.mark.parametrize(
    ("text", "reason"),
    [
        ("", "JSONDecodeError"),
        ("[]", "TypeError"),
        ('{"sha": null, "failures": [], "gaps": []}', "KeyError: 'stops'"),
        ('{"stops": [{"name": "a"}]}', "KeyError: 'said'"),
        ('{"stops": [{"name": 3}]}', "AttributeError"),
        ('{"stops": null}', "TypeError"),
        ('{"stops": [{"name": "a", "said": "b", "charged": "c", "waits": [5]}]}', "AttributeError"),
    ],
)
def test_a_record_of_another_form_is_no_empty_record(
    tmp_path: Path, text: str, reason: str
) -> None:
    (tmp_path / "judge_run.json").write_text(text)
    with pytest.raises(red_runs.Unreadable, match=reason):
        red_runs.failures(tmp_path / "judge_run.json")


@pytest.mark.parametrize(("more", "end"), [(0, "job 11"), (2, "job 11 and 2 more")])
def test_a_long_list_of_names_is_cut_and_counted(more: int, end: str) -> None:
    names = [f"job {number}" for number in range(red_runs.SHOWN_NAMES + more)]
    assert red_runs.told_short(names).endswith(f", {end}")


def test_a_record_that_cannot_be_opened_is_no_empty_record(tmp_path: Path) -> None:
    with pytest.raises(red_runs.Unreadable, match="IsADirectoryError"):
        red_runs.failures(tmp_path)


@pytest.mark.parametrize(
    ("text", "name", "expected"),
    [
        ("Fix Suite.Case", "Suite.Case", True),
        ("Suite.Case.", "Suite.Case", True),
        ("(`Suite.Case`), and more", "Suite.Case", True),
        ("Fix Suite.CaseTwo", "Suite.Case", False),
        ("Fix MySuite.Case", "Suite.Case", False),
        ("Fix Suite.Case/1", "Suite.Case", False),
        ("Fix All/Suite.Case/1", "Suite.Case/1", False),
        ("Fix All/Suite.Case/1", "All/Suite.Case/1", True),
        ("Fix All/Suite.Case/12", "All/Suite.Case/1", False),
        ("Fix Suite", "Suite.Case", False),
        ("the build-tests job", "build", False),
        ("the pre-build job", "build", False),
        ("the build job", "build", True),
        ("the built job", "build", False),
        ("delta::Box::Area(int) const", "delta::Box::Area", True),
        ("delta::Box::AreaOf(int)", "delta::Box::Area", False),
        ("delta::Box::Area::Part()", "delta::Box::Area", False),
        ("other::delta::Box::Area()", "delta::Box::Area", False),
        ("delta::Box::~Box()", "delta::Box::~Box", True),
        ("delta::Box::~Box()", "Box", False),
        ("delta::Box::operator()(int)", "delta::Box::operator()", True),
        ("delta::Map<int,\n    char>::At is run", "delta::Map<int, char>::At", True),
        ("SuiteXCase", "Suite.Case", False),
        ("deltahdl took a net for a variable", "deltahdl.yml", False),
        ("Let deltahdl.yml start again", "deltahdl.yml", True),
        ("", "Suite.Case", False),
    ],
)
def test_a_failure_is_named_only_by_its_whole_name(text: str, name: str, expected: bool) -> None:
    assert red_runs.named(text, name) is expected


@pytest.mark.parametrize(
    ("words", "expected"),
    [
        ([], []),
        (["origin", "main"], ["origin", "main"]),
        (["-u", "origin", "--force", "main"], ["origin", "main"]),
        (["-o", "ci.skip", "origin", "main"], ["origin", "main"]),
        (["--push-option=a", "origin"], ["origin"]),
        (["origin", "-o"], ["origin"]),
    ],
)
def test_options_and_their_values_are_no_refspecs(words: list[str], expected: list[str]) -> None:
    assert red_runs.positional(words) == expected
