import pytest

import red_runs


@pytest.mark.parametrize(("more", "end"), [(0, "job 11"), (2, "job 11 and 2 more")])
def test_a_long_list_of_names_is_cut_and_counted(more: int, end: str) -> None:
    names = [f"job {number}" for number in range(red_runs.SHOWN_NAMES + more)]
    assert red_runs.told_short(names).endswith(f", {end}")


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


@pytest.mark.parametrize(
    ("workflow", "expected"), [("deltahdl.yml", True), ("jsonlint.yml", False)]
)
def test_a_failure_belongs_to_deltahdl_yml_or_to_another_workflow(
    workflow: str, expected: bool
) -> None:
    assert red_runs.Failure(workflow, "a" * 40, "lint").ours() is expected
