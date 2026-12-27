from pathlib import Path

import pytest

import written_files

S = "SRC/main.cpp"
MAIN = "src/main.cpp"
ALL = ["src", "lib/cpp", "test/src"]


@pytest.mark.parametrize(("command", "expected"), [
    (f"rm {S}", [MAIN]),
    ("rm Src/Main.cpp", ["src/Main.cpp"]),
    (f"mv {S} /tmp/x", [MAIN]),
    (f"cp /tmp/a {S}", [MAIN]),
    ("cp -r /tmp/new/src SRC", ["src"]),
    ("cp -r /tmp/new/SRC .", ["src"]),
    (f"sed -i.bak s/a/b/ {S}", [MAIN]),
    (f"echo x > {S}", [MAIN]),
    (f"tee {S} < a", [MAIN]),
    (f"unlink {S}", [MAIN]),
    (f"touch {S}", [MAIN]),
    (f"clang-format -i {S}", [MAIN]),
    ("cd SRC && rm main.cpp", [MAIN]),
    ("cd ../WORK/SRC && rm main.cpp", [MAIN]),
    ("rm -rf ../WORK", ALL),
    ("git -C ../WORK restore .", ALL),
    ("rm Test/SRC/a.cpp", ["test/src/a.cpp"]),
    ("rm DOCS/a", []),
])
def test_a_source_file_named_in_other_letter_case_is_the_one_on_the_disk(
    other_case: Path, command: str, expected: list[str]
) -> None:
    assert written_files.written_scope_paths(command, other_case, other_case) == expected


@pytest.mark.parametrize("command", [f"rm {S}", "rm -rf ../REPOSITORY", "cd SRC && rm main.cpp"])
def test_a_disk_that_tells_the_letters_apart_has_another_file_there(command: str) -> None:
    root = Path("/work/repository")
    assert written_files.written_scope_paths(command, root, root) == []
