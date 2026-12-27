from collections.abc import Callable
from pathlib import Path

import pytest

import guard_bash

MAIN = "src/main.cpp"
STARTS = [
    "bash {folder}/a.sh",
    "source {folder}/a.sh",
    ". {folder}/a.sh",
    "{folder}/a.sh",
    "bash {folder}/outer.sh",
    "cat > {folder}/new.sh <<'EOF'\n{said}\nEOF\nbash {folder}/new.sh",
    "echo '{said}' > {folder}/new.sh; {folder}/new.sh",
]
PYTHON = [
    "python3 {folder}/a.py",
    "python3 {folder}/helper.py",
    "python3 -c 'import os; os.system(\"{said}\")'",
    "python3 <<'EOF'\nimport os\nos.system('{said}')\nEOF",
]
Write = Callable[[str, str], str]


@pytest.fixture(name="put")
def fixture_put(tmp_path: Path) -> Write:
    folder = tmp_path / "texts"
    folder.mkdir()

    def run(form: str, said: str) -> str:
        words = said.split()
        (folder / "a.sh").write_text(f"#!/bin/bash\n{said}\n")
        (folder / "outer.sh").write_text(f"bash {folder}/a.sh\n")
        (folder / "a.py").write_text(f"import subprocess\nsubprocess.run({words})\n")
        (folder / "helper.py").write_text(
            "import subprocess\n\n\ndef git(*args):\n    subprocess.run(['git', *args])\n\n\n"
            f"git('status')\ngit(*{words[1:]})\n"
        )
        return form.replace("{folder}", str(folder)).replace("{said}", said)

    return run


@pytest.mark.parametrize("form", STARTS)
def test_a_commit_in_a_script_is_judged_as_one_in_the_command(
    reasons: Callable[..., str], repository: Path, put: Write, form: str
) -> None:
    (repository / MAIN).write_text("int main()   { return 0; }\n")
    assert f"{MAIN} is not formatted" in reasons(put(form, f"git commit -m a {MAIN}"))


@pytest.mark.parametrize("form", PYTHON)
def test_a_commit_a_python_text_starts_is_refused(
    reasons: Callable[..., str], put: Write, form: str
) -> None:
    assert "The hook cannot tell which files" in reasons(put(form, "git commit -a"))


@pytest.mark.usefixtures("deltahdl_runs")
@pytest.mark.parametrize("form", [*STARTS, *PYTHON])
def test_a_push_in_a_text_is_judged_as_one_in_the_command(put: Write, form: str) -> None:
    data = {"tool_input": {"command": put(form, "git push origin main")}}
    assert guard_bash.called(data, "push")


@pytest.mark.parametrize("form", STARTS)
def test_a_cherry_pick_in_a_script_is_told_to_make_no_commit(
    reasons: Callable[..., str], put: Write, form: str
) -> None:
    assert "git cherry-pick would make a commit" in reasons(put(form, "git cherry-pick main"))


@pytest.mark.parametrize("form", [*STARTS, *PYTHON[:1], *PYTHON[2:]])
@pytest.mark.parametrize(
    ("said", "told"), [("clang-tidy x.cpp", "clang-tidy"), ("cmake --build x", "local_build.py")]
)
def test_a_build_and_a_check_left_to_ci_are_refused_in_a_text(
    reasons: Callable[..., str], put: Write, form: str, said: str, told: str
) -> None:
    assert told in reasons(put(form, said))


@pytest.mark.parametrize("form", [*STARTS, *PYTHON])
def test_a_text_that_only_looks_goes_through(
    reasons: Callable[..., str], put: Write, form: str
) -> None:
    assert not reasons(put(form, "git log -1"))


@pytest.mark.parametrize("text", [
    "import subprocess\nsubprocess.run([unknown(), unknown()])\n",
    "print('git commit')\n",
])
def test_a_program_a_text_does_not_name_is_no_commit_unless_the_text_speaks_of_one(
    reasons: Callable[..., str], tmp_path: Path, text: str
) -> None:
    (tmp_path / "a.py").write_text(text)
    assert not reasons(f"python3 {tmp_path}/a.py")


@pytest.mark.parametrize("command", ["bash run.sh ./notes.txt", "$PY ./notes.txt", "bash -x ./b"])
def test_an_argument_that_names_a_file_is_not_opened_as_a_script(
    reasons: Callable[..., str], repository: Path, command: str
) -> None:
    (repository / "notes.txt").write_text("git commit -m a\n")
    assert not reasons(command)


def test_a_script_of_the_repository_is_not_opened(
    reasons: Callable[..., str], repository: Path
) -> None:
    (repository / "scripts/land.sh").write_text("git push origin main\n")
    assert not reasons("bash scripts/land.sh")
