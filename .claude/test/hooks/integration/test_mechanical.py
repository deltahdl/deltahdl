import pytest

import mechanical

BUILD = "src/CMakeLists.txt"


@pytest.fixture()
def staged(repository, git):
    def run(files):
        for name, text in files.items():
            if text is None:
                (repository / name).unlink()
            else:
                (repository / name).write_text(text)
        git(repository, "add", "--all")
        return mechanical.staged_problems(repository)

    return run


@pytest.mark.parametrize("files", [
    {},
    {"README.md": "Changed.\n"},
    {"src/main.cpp": "#include <vector>\nint main() { return 0; }\n"},
    {"src/spare.cpp": "\n"},
    {"src/spare.cpp": None, BUILD: "add_library(deltahdl\n  main.cpp\n)\n"},
])
def test_a_mechanical_commit_is_explained(staged, files):
    assert staged(files) == []


@pytest.mark.parametrize(("files", "expected"), [
    ({"src/main.cpp": "int main() { return 1; }\n"}, "src/main.cpp:1: changes 0 into 1"),
    ({"src/new.cpp": "int a;\n"}, "src/new.cpp: the commit adds the file, which is not a mechanical change"),
    ({"src/notes.txt": "a\n"}, "src/notes.txt: the commit adds the file, which is not a mechanical change"),
    ({"src/spare.cpp": None}, "src/spare.cpp: the commit deletes the file, but a file it keeps still names spare.cpp"),
    ({BUILD: None}, "src/CMakeLists.txt: the commit deletes the file, which is not a mechanical change"),
    ({BUILD: "add_library(deltahdl\n  main.cpp\n)\n"}, "src/CMakeLists.txt:3: removes 'spare.cpp', which names more than files the commit deletes"),
    ({"test/src/unit/test_main.cpp": "int Spare;\n", "src/spare.cpp": "\n"}, "src/spare.cpp:1: removes Spare, whose name still occurs elsewhere"),
])
def test_any_other_commit_is_named(staged, files, expected):
    assert expected in "\n".join(staged(files))


def test_a_file_that_becomes_a_program_is_named(staged, repository):
    (repository / "src/spare.cpp").unlink()
    (repository / "src/spare.cpp").symlink_to("main.cpp")
    assert staged({}) == ["src/spare.cpp: the commit changes the mode or type of the file, which is not a mechanical change"]


def test_a_source_file_of_another_kind_is_named(staged, repository, git):
    staged({"src/notes.txt": "a\n"})
    git(repository, "commit", "--quiet", "--message", "Add notes")
    assert staged({"src/notes.txt": "b\n"}) == ["src/notes.txt: only C++ sources and headers can change mechanically"]


@pytest.mark.parametrize(("new", "status", "expected"), [("int  a;\n", 0, ""), ("int b;\n", 1, "renames a to b outside any function")])
def test_two_files_can_be_compared_by_hand(exit_code, capsys, tmp_path, new, status, expected):
    (tmp_path / "old.cpp").write_text("int a;\n")
    (tmp_path / "new.cpp").write_text(new)
    code = exit_code("mechanical.py", str(tmp_path / "old.cpp"), str(tmp_path / "new.cpp"))
    assert (code, expected in capsys.readouterr().out) == (status, True)


def test_comparing_by_hand_needs_two_files(exit_code):
    assert exit_code("mechanical.py", "old.cpp") == 2
