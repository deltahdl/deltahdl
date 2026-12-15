import ast

import pytest

from assert_python_coverage_of_each_tier.outside_calls import (
    imported_names, outside_calls,
)


def _calls_in(source: str) -> list[str]:
    tree = ast.parse(source)
    return outside_calls(tree.body, imported_names(tree))


@pytest.mark.parametrize(("source", "call"), [
    ("open('a')", "builtins.open"),
    ("import os\nos.listdir('.')", "os.listdir"),
    ("import os.path\nos.path.exists('a')", "os.path.exists"),
    ("import os as system\nsystem.stat('a')", "os.stat"),
    ("import os\nos.cpu_count()", "os.cpu_count"),
    ("from os import path\npath.isdir('a')", "os.path.isdir"),
    ("from subprocess import run as start\nstart(['a'])", "subprocess.run"),
    ("import subprocess\nsubprocess.Popen(['a'])", "subprocess.Popen"),
    ("import shutil\nshutil.copytree('a', 'b')", "shutil.copytree"),
    ("import socket\nsocket.socket()", "socket.socket"),
    ("import tempfile\ntempfile.TemporaryDirectory()",
     "tempfile.TemporaryDirectory"),
    ("import glob\nglob.glob('*')", "glob.glob"),
    ("import runpy\nrunpy.run_path('a')", "runpy.run_path"),
    ("import pytest\npytest.main(['a'])", "pytest.main"),
])
def test_a_listed_function_of_a_module_reaches_outside(
    source: str, call: str,
) -> None:
    assert _calls_in(source) == [call]


@pytest.mark.parametrize("method", [
    "read_text", "write_text", "read_bytes", "write_bytes", "open", "mkdir",
    "touch", "unlink", "rmdir", "rename", "iterdir", "glob", "rglob", "exists",
    "is_file", "is_dir", "stat", "chmod", "resolve",
])
def test_a_method_of_a_path_reaches_outside(method: str) -> None:
    assert _calls_in(f"path.{method}()") == [f".{method}"]


def test_a_method_of_a_path_another_module_defines_reaches_outside() -> None:
    assert _calls_in("from lib.common import BINARY\nBINARY.exists()") == [".exists"]


def test_a_method_of_a_path_made_in_place_reaches_outside() -> None:
    assert _calls_in("from pathlib import Path\nPath('a').read_text()") == [
        ".read_text",
    ]


def test_replacing_a_file_reaches_outside() -> None:
    assert _calls_in("path.replace(target)") == [".replace"]


@pytest.mark.parametrize("source", [
    "text.replace('a', 'b')",
    "text.replace('a', 'b', 1)",
    "text.replace('a', count=1)",
    "import ast\nast.walk(tree)",
    "import os\nos.getpid()",
    "import os.path\nos.path.join('a', 'b')",
    "import sys\nsys.stdout.write('a')",
    "print('a')",
    "handlers[0]()",
    "from . import own\nown.helper()",
])
def test_a_call_that_stays_in_the_process_is_not_listed(source: str) -> None:
    assert not _calls_in(source)


def test_a_call_in_a_function_defined_inside_is_not_the_outer_bodys() -> None:
    assert not _calls_in("def inner():\n    open('a')\n")


def test_a_call_in_the_default_of_a_function_defined_inside_is_the_outer_bodys(
) -> None:
    assert _calls_in("def inner(lines=open('a')):\n    pass\n") == ["builtins.open"]


def test_a_call_in_a_lambda_is_the_outer_bodys() -> None:
    assert _calls_in("read = lambda: open('a')") == ["builtins.open"]


def test_each_call_is_listed_once_in_order() -> None:
    assert _calls_in("path.stat()\nopen('a')\nopen('b')") == [
        ".stat", "builtins.open",
    ]
