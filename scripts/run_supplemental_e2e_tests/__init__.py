import argparse
import contextlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from lib.python.run_tests_common import (
    BINARY, REPO_ROOT, check_binary, print_result, run_reported,
    write_case_marker,
)

TEST_DIR = REPO_ROOT / "test" / "src" / "e2e"

SHARD_TEXT = re.compile(r"([0-9]+)/([0-9]+)")

STATUS_TEXT = re.compile(r"[+-]?[0-9]+")

BEFORE_SUFFIX = ".before"

FILES_SUFFIX = ".files"

NO_SOURCE_SUFFIX = ".nosource"

LIBRARY_SOURCE_SUFFIX = ".c"

ARTIFACT_SUFFIX = ".artifact"
ARTIFACT_RECORD_SUFFIX = ".artifact.expected"

VCD_DATE_SECTION = re.compile(r"\$date\b.*?\$end\b", re.DOTALL)


def visible_output(result: subprocess.CompletedProcess[str]) -> str:
    combined = f"{result.stdout}{result.stderr}"
    return combined.replace(f"{REPO_ROOT}{os.sep}", "")


def text_of(path: Path) -> str | None:
    if not path.exists():
        return None
    return path.read_text()


def lines_of(path: Path) -> list[str] | None:
    text = text_of(path)
    if text is None:
        return None
    return [line for line in text.splitlines() if line]


def command_line(sv_path: Path) -> list[str]:
    bare = text_of(sv_path.with_suffix(NO_SOURCE_SUFFIX)) is not None
    source = [] if bare else [str(sv_path)]
    return [str(BINARY), *source, *(lines_of(sv_path.with_suffix(".args")) or [])]


def run_before(
    sv_path: Path, arguments: list[str], work_dir: str,
) -> str | None:
    before_path = sv_path.with_suffix(BEFORE_SUFFIX)
    try:
        result = run_reported(
            [str(BINARY), str(sv_path), *arguments], timeout=30, cwd=work_dir,
        )
    except subprocess.TimeoutExpired:
        return f"{before_path.name}: TIMEOUT"
    if result.returncode == 0:
        return None
    return (
        f"{before_path.name}: exited {result.returncode}\n"
        f"{visible_output(result)}"
    )


def expected_status(sv_path: Path) -> int:
    status_path = sv_path.with_suffix(".exit")
    text = text_of(status_path)
    if text is None:
        return 0
    status = text.strip()
    if not STATUS_TEXT.fullmatch(status):
        msg = f"{status_path}: expected an exit status, got {status!r}"
        raise ValueError(msg)
    return int(status)


def artifact_name(sv_path: Path) -> Path | None:
    named = sv_path.with_suffix(ARTIFACT_SUFFIX)
    lines = lines_of(named)
    if lines is None:
        return None
    if len(lines) != 1:
        msg = f"{named}: expected one file name, got {len(lines)}"
        raise ValueError(msg)
    return Path(lines[0])


def normalise_artifact(text: str) -> str:
    return VCD_DATE_SECTION.sub("$date $end", text)


def compare_artifact(sv_path: Path, artifact: Path, work_dir: str) -> str | None:
    record = sv_path.with_name(sv_path.stem + ARTIFACT_RECORD_SUFFIX)
    record_text = text_of(record)
    if record_text is None:
        return f"{record.name}: no recorded contents for {artifact}"
    written = text_of(Path(work_dir) / artifact)
    if written is None:
        return f"{artifact}: the run wrote no such file"
    actual = normalise_artifact(written)
    recorded = normalise_artifact(record_text)
    if actual.rstrip("\n") == recorded.rstrip("\n"):
        return None
    return f"{artifact} expected:\n{recorded}got:\n{actual}"


def case_files(sv_path: Path) -> Path | None:
    files = sv_path.with_suffix(FILES_SUFFIX)
    if not files.is_dir():
        return None
    return files


def library_source(sv_path: Path) -> Path | None:
    source = sv_path.with_suffix(LIBRARY_SOURCE_SUFFIX)
    if not source.exists():
        return None
    return source


def shared_library_extension() -> str:
    if sys.platform == "darwin":
        return ".dylib"
    return ".so"


def library_command(source: Path, output: Path) -> list[str]:
    command = ["cc", "-shared", "-fPIC"]
    if sys.platform == "darwin":
        command.append("-Wl,-undefined,dynamic_lookup")
    include = str(REPO_ROOT / "src" / "simulator")
    return [*command, "-I", include, "-o", str(output), str(source)]


def build_case_library(sv_path: Path, work_dir: str) -> str | None:
    source = library_source(sv_path)
    if source is None:
        return None
    output = Path(work_dir) / f"{sv_path.stem}{shared_library_extension()}"
    result = run_reported(library_command(source, output), timeout=60)
    if result.returncode == 0:
        return None
    return f"{source.name}: cc exited {result.returncode}\n{result.stderr}"


def needs_work_dir(sv_path: Path, wants_dir: bool) -> bool:
    return (
        wants_dir
        or case_files(sv_path) is not None
        or library_source(sv_path) is not None
    )


def copy_case_files(sv_path: Path, work_dir: str) -> None:
    files = case_files(sv_path)
    if files is not None:
        shutil.copytree(files, work_dir, dirs_exist_ok=True)


def prepare_work_dir(sv_path: Path, work_dir: str) -> str | None:
    copy_case_files(sv_path, work_dir)
    return build_case_library(sv_path, work_dir)


def collect_tests() -> list[tuple[Path, Path]]:
    tests: list[tuple[Path, Path]] = []
    for sv in sorted(TEST_DIR.glob("*.sv")):
        expected = sv.with_suffix(".expected")
        if expected.exists():
            tests.append((sv, expected))
    return tests


def case_outcome(
    expected_text: str,
    result: subprocess.CompletedProcess[str],
    status: int,
    artifact_detail: str | None,
) -> tuple[bool, str]:
    actual = visible_output(result)
    if actual.rstrip("\n") != expected_text.rstrip("\n"):
        return False, f"expected:\n{expected_text}got:\n{actual}"
    if result.returncode != status:
        return False, f"expected exit status {status}, got {result.returncode}"
    if artifact_detail is not None:
        return False, artifact_detail
    return True, ""


def run_test(sv_path: Path, expected_path: Path) -> tuple[bool, str]:
    expected_text = expected_path.read_text()
    try:
        status = expected_status(sv_path)
        artifact = artifact_name(sv_path)
    except ValueError as exc:
        return False, str(exc)

    before = lines_of(sv_path.with_suffix(BEFORE_SUFFIX))
    artifact_detail: str | None = None
    with contextlib.ExitStack() as stack:
        work_dir = ""
        if needs_work_dir(sv_path, before is not None or artifact is not None):
            work_dir = stack.enter_context(tempfile.TemporaryDirectory())
            prepared = prepare_work_dir(sv_path, work_dir)
            if prepared is not None:
                return False, prepared
        if before is not None:
            detail = run_before(sv_path, before, work_dir)
            if detail is not None:
                return False, detail
        try:
            result = run_reported(
                command_line(sv_path), timeout=30, cwd=work_dir or None,
            )
        except subprocess.TimeoutExpired:
            return False, "TIMEOUT"
        if artifact is not None:
            artifact_detail = compare_artifact(sv_path, artifact, work_dir)

    return case_outcome(expected_text, result, status, artifact_detail)


def shard(text: str) -> slice:
    match = SHARD_TEXT.fullmatch(text)
    if match is None or int(match[1]) >= int(match[2]):
        msg = f"expected INDEX/COUNT with INDEX below COUNT, got {text!r}"
        raise argparse.ArgumentTypeError(msg)
    return slice(int(match[1]), None, int(match[2]))


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Run the supplemental end-to-end suite against deltahdl.",
    )
    parser.add_argument(
        "--shard",
        default=slice(None),
        metavar="INDEX/COUNT",
        type=shard,
        help="Run every COUNTth case, from the one numbered INDEX, counting from 0.",
    )
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    check_binary()

    tests = collect_tests()[args.shard]
    if not tests:
        print(f"error: no test pairs found in {TEST_DIR}", file=sys.stderr)
        sys.exit(1)

    passed = 0
    failed = 0
    for sv_path, expected_path in tests:
        name = sv_path.stem
        write_case_marker("start", name)
        ok, detail = run_test(sv_path, expected_path)
        write_case_marker("end", name)
        print_result(ok, name)
        passed += ok
        failed += not ok
        if detail:
            for line in detail.splitlines():
                print(f"    {line}")

    total = passed + failed
    print(f"\nsupplemental-e2e-tests summary: {passed}/{total} passed, {failed} failed")
    sys.exit(min(failed, 1))
