import ctypes
import socket
import subprocess
import sys
from pathlib import Path


def test_a_case_that_opens_a_file() -> None:
    assert Path(__file__).read_text(encoding="utf-8")


def test_a_case_that_asks_whether_a_path_exists() -> None:
    assert not Path("no-such-file").exists()


def test_a_case_that_starts_a_program() -> None:
    completed = subprocess.run([sys.executable, "-c", ""], check=False)
    assert completed.returncode == 0


def test_a_case_that_loads_a_shared_library() -> None:
    assert ctypes.CDLL("libutil.so.1")


def test_a_case_that_opens_a_socket() -> None:
    with socket.socket() as opened:
        assert opened.fileno() >= 0
