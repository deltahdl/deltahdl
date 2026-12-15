from unittest.mock import patch

from lib.python import run_tests_common


def _metadata_in(text: str) -> dict[str, str]:
    with patch.object(run_tests_common, "source_text", return_value=text):
        return run_tests_common.parse_metadata("test.sv")


def test_extracts_all_fields() -> None:
    assert _metadata_in(
        "/*\n:name: foo\n:type: simulation elaboration parsing\n"
        ":tags: 7.3.2\n:should_fail_because: bad code\n*/\n"
        "module top; endmodule\n"
    ) == {
        "name": "foo",
        "type": "simulation elaboration parsing",
        "tags": "7.3.2",
        "should_fail_because": "bad code",
    }


def test_returns_empty_dict_when_no_comment() -> None:
    assert not _metadata_in("module bare; endmodule\n")


def test_returns_empty_type_when_absent() -> None:
    assert set(_metadata_in(
        "/*\n:name: no_type\n:tags: 5.10\n*/\nmodule m; endmodule\n"
    )) == {"name", "tags"}
