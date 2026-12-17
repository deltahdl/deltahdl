import pytest

import filing


@pytest.mark.parametrize(
    "command",
    [
        "gh issue create --title 'A port; its width' --body-file b.md",
        "gh issue new --title A --label '§5,IEEE 1800-2023'",
        "gh issue create \\\n  --title 'This needs decision' \\\n  --label hooks",
        "gh issue create --repo deltahdl/deltahdl --title A",
        "gh issue create -R github.com/deltahdl/deltahdl --title A",
        "cd /tmp && url=$(gh issue create --title A) && echo \"$url\"",
        "for n in 1 2; do gh issue create --title \"$n\"; done",
        "gh issue create --title A --label \"$LABEL\" > out.txt",
        "gh issue create --title A --body-file - <<'EOF'\nneeds decision\nEOF",
    ],
)
def test_an_issue_filed_for_a_finding_is_refused(command: str) -> None:
    assert filing.refusals(command) == [filing.REFUSAL]


@pytest.mark.parametrize(
    "command",
    [
        "gh issue create --title A --label 'needs decision' --label '§5'",
        "gh issue create --title A --label 'IEEE 1800-2023,needs decision,§5'",
        "gh issue create --title A --label='needs decision'",
        "gh issue create \\\n  --title A \\\n  -l \"needs decision\"",
        "gh issue create --repo 10U-Labs-LLC/assert-no-comments --title A",
        "gh issue create -R 10U-Labs-LLC/assert-no-comments --title A",
    ],
)
def test_a_decision_or_another_repository_s_issue_is_filed(command: str) -> None:
    assert not filing.refusals(command)


@pytest.mark.parametrize(
    "command",
    [
        "gh issue edit 5 --add-label hooks",
        "grep -rn 'gh issue create' .claude",
        "git commit -F - <<'EOF'\nRefuse gh issue create\nEOF",
    ],
)
def test_a_command_that_files_nothing_passes(command: str) -> None:
    assert not filing.refusals(command)


def test_a_filing_the_hook_cannot_read_is_refused() -> None:
    assert filing.refusals("gh issue create --title 'A") == [filing.UNREAD]
