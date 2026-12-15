from assert_python_coverage_of_each_tier import Function, functions_of

SOURCE = """import os

LIMIT = 3


@cached
def reads(path):
    return path.read_text()


class Runner:
    def start(self):
        def inner():
            return LIMIT
        return inner
"""


def _by_name(source: str) -> dict[str, Function]:
    return {f.name: f for f in functions_of({"m.py": source})}


def test_a_function_calling_outside_is_held_with_its_call() -> None:
    assert _by_name(SOURCE)["reads"] == Function(
        "m.py", "reads", frozenset({8}), (".read_text",),
    )


def test_a_method_is_a_function_of_the_module() -> None:
    assert _by_name(SOURCE)["start"].outside == ()


def test_a_function_defined_inside_another_is_named_after_it() -> None:
    assert _by_name(SOURCE)["start.inner"].lines == frozenset({14})


def test_the_lines_of_a_function_leave_out_one_defined_inside_it() -> None:
    assert _by_name(SOURCE)["start"].lines == frozenset({13, 15})


def test_the_module_body_holds_the_lines_outside_every_function() -> None:
    assert _by_name(SOURCE)["<module>"].lines == frozenset(
        {1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12},
    )


def test_a_body_opening_with_a_decorated_function_starts_at_the_decorator(
) -> None:
    source = "def outer():\n    @cached\n    def inner():\n        pass\n    return inner\n"
    assert _by_name(source)["outer"].lines == frozenset({2, 3, 5})


def test_an_empty_source_holds_no_function() -> None:
    assert not functions_of({"m.py": ""})
