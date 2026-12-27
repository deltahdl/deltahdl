from pathlib import Path

import pytest

import commit_files
import guard_bash

COMMIT = "git commit -F message.txt"


def message(repository: Path, command: str) -> str | None:
    (repository / "message.txt").write_text("A title\n")
    calls = guard_bash.git_calls(command, repository, repository)
    return commit_files.message(next(call for call in calls if call.name == "commit"), repository)


@pytest.mark.parametrize(
    "command",
    [
        COMMIT,
        "git commit -F - < message.txt",
        "S=.; git commit -F $S/message.txt",
        "M=message.txt; git commit -F $M",
        "M=message.txt git commit -F message.txt",
        f"cat message.txt; {COMMIT}",
        f"wc -c < message.txt && {COMMIT}",
        f"[ -s message.txt ] && {COMMIT}",
        f"[[ -s message.txt ]] && {COMMIT}",
        f"if test -s message.txt; then {COMMIT}; fi",
        f"if ! grep -q x message.txt; then {COMMIT}; fi",
        f"echo x > other.txt; {COMMIT}",
        f"{COMMIT}; echo x > message.txt",
        f"{COMMIT} && rm message.txt",
        f"cat message.txt; bash -c '{COMMIT}'",
        f"bash -c '{COMMIT}'; echo x > message.txt",
    ],
)
def test_a_message_file_that_nothing_writes_before_the_commit_is_read(
    repository: Path, command: str
) -> None:
    assert message(repository, command) == "A title\n"


@pytest.mark.parametrize(
    "command",
    [
        f"echo x > message.txt; {COMMIT}",
        f"echo x >> ./message.txt && {COMMIT}",
        f"cat > message.txt <<'EOF'\nx\nEOF\n{COMMIT}",
        f"echo x | tee message.txt; {COMMIT}",
        f"cp other.txt message.txt; {COMMIT}",
        f"mv other.txt message.txt; {COMMIT}",
        f"sed -i '' s/A/B/ message.txt; {COMMIT}",
        f"python3 - <<'EOF'\nopen('message.txt', 'w')\nEOF\n{COMMIT}",
        f"python3 -c \"open('message.txt', 'w')\"; {COMMIT}",
        f"A=$(echo x > message.txt); {COMMIT}",
        f"echo $(echo x > message.txt); {COMMIT}",
        f"git log -1 --format=%B > message.txt; {COMMIT}",
        f"{{ echo x; }} > message.txt; {COMMIT}",
        f"if echo x > message.txt; then {COMMIT}; fi",
        f"M=message.txt; echo x > $M; {COMMIT}",
        "M=message.txt; echo x > $M; git commit -F $M",
        "M=message.txt; echo x > message.txt; git commit -F $M",
        "S=.; echo x > $S/message.txt; git commit -F $S/message.txt",
        "echo x > message.txt; git commit -F - < message.txt",
        f"echo x > message.txt; bash -c '{COMMIT}'",
        f"bash -c 'echo x > message.txt; {COMMIT}'",
        f"echo x > message.txt; bash <<'EOF'\n{COMMIT}\nEOF",
    ],
)
def test_a_message_file_that_may_be_written_before_the_commit_is_not_read(
    repository: Path, command: str
) -> None:
    assert message(repository, command) is None


def test_a_message_file_under_the_home_of_an_unknown_user_is_read_from_the_current_folder(
    repository: Path,
) -> None:
    (repository / "~nosuchuser").mkdir()
    (repository / "~nosuchuser/x").write_text("Another title\n")
    assert message(repository, "git commit -F ~nosuchuser/x") == "Another title\n"


@pytest.mark.parametrize("name", ["$M", "$S/message.txt", "\"$(ls message.txt)\"", "missing.txt"])
def test_a_message_file_that_cannot_be_found_is_not_read(repository: Path, name: str) -> None:
    assert message(repository, f"git commit -F {name}") is None
