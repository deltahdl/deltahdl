from collections.abc import Iterator
from contextlib import contextmanager
from unittest.mock import patch


@contextmanager
def command_line(*options: str) -> Iterator[None]:
    with (
        patch("sys.argv", ["run_sv_tests.py", *options]),
        patch.dict("os.environ", {"LANGUAGE": "C"}),
    ):
        yield
