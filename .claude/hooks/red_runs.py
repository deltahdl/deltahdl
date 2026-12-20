import json
import re
import shlex
from collections.abc import Iterable
from pathlib import Path

import rules

RECORD = "judge_run.json"
MAIN = "main"
REDIRECTED = re.compile(r"\s\d*[<>].*")
EVERY_BRANCH = {"--all", "--branches", "--mirror"}
VALUED = {"-o", "--push-option", "--receive-pack", "--exec", "--repo"}
HELD = ("src/", "test/src/", "lib/cpp/")
SHOWN_NAMES = 12
Failure = dict[str, str]


class Unreadable(ValueError):
    pass


def record_path(root: Path) -> Path:
    folder = rules.git(root, "rev-parse", "--path-format=absolute", "--git-common-dir")
    return Path(folder.strip()) / RECORD


def failures(path: Path) -> list[Failure]:
    try:
        held = json.loads(path.read_text())
        return [
            {key: " ".join(entry[key].split()) for key in ("name", "said", "charged")}
            for entry in held["stops"]
        ]
    except FileNotFoundError:
        return []
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as error:
        raise Unreadable(f"{type(error).__name__}: {error}") from error


def sole_job(root: Path) -> str | None:
    path = record_path(root)
    names = list(dict.fromkeys(failure["name"] for failure in failures(path)))
    if not names:
        return None
    more = len(names) - SHOWN_NAMES
    left = f" and {more} more, every one under stops in {path}" if more > 0 else ""
    return f"{rules.RED_RULES} The failures: {', '.join(names[:SHOWN_NAMES])}{left}."


def positional(words: Iterable[str]) -> list[str]:
    found = []
    stream = iter(words)
    for word in stream:
        if word in VALUED:
            next(stream, None)
        elif not word.startswith("-"):
            found.append(word)
    return found


def sent_by_default(root: Path, branch: str) -> bool:
    place = f"refs/heads/{branch}"
    target = rules.git(root, "for-each-ref", "--format=%(push:short)", place).strip()
    return MAIN in (branch, target.partition("/")[2])


def tips(root: Path, arguments: str) -> list[str]:
    try:
        words = shlex.split(REDIRECTED.sub("", arguments))
    except ValueError:
        return ["HEAD"]
    if EVERY_BRANCH & set(words):
        return [MAIN]
    branch = rules.git(root, "branch", "--show-current").strip()
    refspecs = positional(words)[1:]
    if not refspecs:
        return ["HEAD"] if "--tags" not in words and sent_by_default(root, branch) else []
    found = []
    for refspec in refspecs:
        source, colon, target = refspec.removeprefix("+").partition(":")
        target = (target if colon else source).removeprefix("refs/heads/")
        if "$" in refspec or "`" in refspec:
            found.append("HEAD")
        elif "*" in target or not source and not target:
            found.append(MAIN)
        elif target == MAIN or target == "HEAD" and branch == MAIN:
            found.append(source or "HEAD")
    return found


def named(text: str, name: str) -> bool:
    edges = rf"(?<![\w./~-])(?<!::){re.escape(name)}(?![\w-]|[./]\w|::)"
    return re.search(edges, " ".join(text.split())) is not None


def touches_deltahdl(root: Path, sent: Iterable[str]) -> bool:
    for tip in sent:
        listed = rules.git(
            root, "log", "--format=", "--name-only", "--no-renames", f"origin/{MAIN}..{tip}"
        )
        if any(name.startswith(HELD) for name in listed.splitlines()):
            return True
    return False


def unnamed(root: Path, text: str, sent: str) -> list[str]:
    path = record_path(root)
    try:
        held = failures(path)
    except Unreadable as error:
        return [
            f"{path}, where judge_run.py keeps what its last verdict listed, cannot be read"
            f" ({error}), so whether main is red is unknown: mend it by hand, then {sent} again."
        ]
    if not held or any(named(text, failure["name"]) for failure in held):
        return []
    listed = [f"  {told['name']}: {told['said']} (charged to {told['charged']})" for told in held]
    return [
        "\n".join([
            f"The last verdict of judge_run.py lists these failures, and this {sent} names none of"
            " them:",
            *listed,
            "Until CI passes the sole job is to fix them. Name each one fixed in the message of the"
            f" commit that fixes it, written as it stands here. One is enough to let the {sent}"
            " through; nothing else a commit says is.",
        ])
    ]


def problems(root: Path, pushes: Iterable[str], message: str) -> list[str]:
    sent = list(dict.fromkeys(tip for arguments in pushes for tip in tips(root, arguments)))
    if not sent or not touches_deltahdl(root, sent):
        return []
    texts = [rules.git(root, "log", "--format=%B", f"origin/{MAIN}..{tip}") for tip in sent]
    return unnamed(root, "\n".join([*texts, message]), "push")
