import json
import time
from collections.abc import Callable
from pathlib import Path

import pytest

import github

Serve = Callable[..., list[float]]
UNKNOWN = {"type": "NOT_FOUND", "message": "no such issue"}
LIMITED = {"type": "RATE_LIMITED", "message": "wait"}
SCRIPT = """
path = {path!r}
asked = int(open(path).read()) + 1
open(path, "w").write(str(asked))
if asked <= {failures}:
    sys.exit("no network")
print({printed!r} or " ".join(sys.argv[1:]))
sys.exit({code})
"""


@pytest.fixture(name="serve")
def fixture_serve(
    tmp_path: Path, program: Callable[[str, str], Path], monkeypatch: pytest.MonkeyPatch
) -> Serve:
    def leave(printed: str, code: int = 0, failures: int = 0) -> list[float]:
        path, waits = tmp_path / "asked", list[float]()
        path.write_text("0")
        monkeypatch.setattr(time, "sleep", waits.append)
        program("gh", SCRIPT.format(path=str(path), printed=printed, code=code, failures=failures))
        return waits

    return leave


def said(repository: object, *errors: dict[str, str]) -> str:
    return json.dumps({"data": {"repository": repository}, "errors": list(errors)})


@pytest.mark.parametrize("errors", [[], [UNKNOWN]])
def test_the_repository_is_asked_what_a_question_holds(
    serve: Serve, tmp_path: Path, errors: list[dict[str, str]]
) -> None:
    serve(said({"i5": None}, *errors), code=len(errors))
    assert github.told_of(tmp_path, "i5: issue(number: 5) { state }") == {"i5": None}


def test_gh_is_given_its_arguments_as_they_stand(serve: Serve, tmp_path: Path) -> None:
    serve("")
    assert github.gh(tmp_path, "api", "graphql").stdout == "api graphql\n"


def test_a_question_that_fails_is_asked_again(serve: Serve, tmp_path: Path) -> None:
    waits = serve(said({"a": 1}), failures=len(github.DELAYS))
    told = github.told_of(tmp_path, "a")
    assert (told, [wait for wait in waits if wait >= 1]) == ({"a": 1}, list(github.DELAYS))


@pytest.mark.parametrize(
    ("printed", "code"),
    [("no JSON", 0), (said(None, UNKNOWN), 1), (said({"i5": None}, LIMITED), 1), (" ", 1)],
)
def test_no_answer_is_an_error_after_the_last_try(
    serve: Serve, tmp_path: Path, printed: str, code: int
) -> None:
    serve(printed, code)
    with pytest.raises(github.Unanswered, match="3 tries, the last ending in"):
        github.told_of(tmp_path, "a")
