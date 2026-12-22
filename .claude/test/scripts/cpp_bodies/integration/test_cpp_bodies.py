from collections.abc import Callable

import pytest

import judge_run

SOURCE = """namespace delta {

int Box::Area(
    int scale) const {
  if (scale > 0) {
    return scale * size_;
  }
  return size_;
}

int Edge() { return 1; }
}
"""


@pytest.fixture(name="pushed_box")
def fixture_pushed_box(monkeypatch: pytest.MonkeyPatch) -> Callable[[str], judge_run.Push]:
    def push(source: str) -> judge_run.Push:
        added = "".join(f"+{line}\n" for line in source.splitlines())
        diff = f"+++ b/src/box.cpp\n@@ -0,0 +1,{len(source.splitlines())} @@\n{added}"
        monkeypatch.setattr(
            judge_run, "run", lambda arguments: diff if arguments[1] == "diff" else source
        )
        return judge_run.Push("a" * 40, "base")

    return push


@pytest.mark.parametrize(
    ("line", "signature", "expected"),
    [
        (6, "delta::Box::Area(int) const", "src/box.cpp"),
        (8, "delta::Box::Area(int) const", "src/box.cpp"),
        (8, "delta::Edge()", None),
        (11, "delta::Edge()", "src/box.cpp"),
        (11, "delta::Box::Area(int) const", None),
    ],
)
def test_the_judge_charges_a_gap_to_the_file_whose_function_holds_its_line(
    pushed_box: Callable[[str], judge_run.Push], line: int, signature: str, expected: str | None
) -> None:
    assert pushed_box(SOURCE).gap_file(line, signature) == expected
