from collections.abc import Callable, Mapping
from pathlib import Path

import pytest


@pytest.fixture()
def repo_root() -> Path:
    return Path(__file__).resolve().parents[3]


@pytest.fixture()
def make_tree(tmp_path: Path) -> Callable[[Mapping[str, str]], Path]:
    def _make(files: Mapping[str, str]) -> Path:
        root = tmp_path / "tree"
        root.mkdir(exist_ok=True)
        for name, text in files.items():
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        return root
    return _make
