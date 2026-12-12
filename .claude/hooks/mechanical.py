"""Decide whether a change to C++ files is mechanical, the only kind lrm.py work --none may carry (#5531).

python3 .claude/hooks/mechanical.py OLD NEW     prints each difference between two files that no item explains

A difference is mechanical when it is one of:
- a local name renamed the same way everywhere in the function that declares it;
- a U suffix added to an integer literal, or an unsigned cast wrapped around an expression,
  where that literal or cast is an operand of a bitwise or shift operator;
- a one-character string literal becoming the same character literal;
- whitespace and line breaks;
- an #include line added or removed;
- a whole definition at namespace scope removed when its name occurs nowhere else in the repository;
- a whole gtest case (TEST, TEST_F or TEST_P) removed, since it defines nothing another file can name;
- a whole .cpp or .h file deleted when no C++ or build file the commit keeps names it, and no C++ file the
  commit keeps uses a name it defines with external linkage, a member defined outside its class counting as
  its class's name and a forward declaration as no name (#13008);
- a line removed from a CMakeLists.txt when all it names is files the same commit deletes, by their path from
  that directory or, beside it, by their stem (#13008).
Anything else is not, and needs clauses declared.
"""

import difflib
import posixpath
import re
import sys

import citations
import rules

CPP_SUFFIXES = (".cpp", ".h")
CPP_PATHS = ("*.cpp", "*.h")
BUILD_PATHS = ("*CMakeLists.txt", "*.cmake")
PUNCTUATORS = sorted(
    [
        "...", "<<=", ">>=", "->*", "<=>", "::", "->", ".*", "++", "--", "<<", ">>", "<=", ">=", "==", "!=",
        "&&", "||", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "##",
    ],
    key=len,
    reverse=True,
)
SCANNERS = [
    ("space", re.compile(r"\s+")),
    ("comment", re.compile(r"//[^\n]*|/\*.*?\*/", re.S)),
    ("string", re.compile(r'(?:u8|u|U|L)?R"([^(\s\\]{0,16})\((?:.|\n)*?\)\1"', re.S)),
    ("string", re.compile(r'(?:u8|u|U|L)?"(?:\\.|[^"\\\n])*"')),
    ("char", re.compile(r"(?:u8|u|U|L)?'(?:\\.|[^'\\\n])+'")),
    ("number", re.compile(r"\.?\d(?:[eEpP][+-]|[\w.']|)*")),
    ("ident", re.compile(r"[A-Za-z_]\w*")),
    ("punct", re.compile("|".join(re.escape(p) for p in PUNCTUATORS))),
    ("punct", re.compile(r"[{}\[\]()<>;:,.?+\-*/%^&|~!=#\\@$]")),
]
DIRECTIVE = re.compile(r"#(?:\\\n|[^\n])*")
INCLUDE = re.compile(r"#\s*include\b")
BUILD_COMMAND = re.compile(r"^\s*[A-Za-z_]\w*\s*\(")
GTEST_MACROS = {"TEST", "TEST_F", "TEST_P"}
BITWISE = {"<<", ">>", "&", "|", "^", "~", "<<=", ">>=", "&=", "|=", "^="}
UNSIGNED_TYPES = {
    "unsigned", "unsigned int", "unsigned long", "unsigned long long", "unsigned short", "unsigned char",
    "uint8_t", "uint16_t", "uint32_t", "uint64_t", "size_t", "std :: uint8_t", "std :: uint16_t",
    "std :: uint32_t", "std :: uint64_t", "std :: size_t", "PLI_UINT16", "PLI_UINT32", "PLI_UINT64", "PLI_UBYTE8",
}
KEYWORDS = {
    "alignas", "alignof", "and", "asm", "auto", "bool", "break", "case", "catch", "char", "class", "co_await",
    "co_return", "co_yield", "concept", "const", "consteval", "constexpr", "constinit", "const_cast", "continue",
    "decltype", "default", "delete", "do", "double", "dynamic_cast", "else", "enum", "explicit", "export",
    "extern", "false", "float", "for", "friend", "goto", "if", "inline", "int", "long", "mutable", "namespace",
    "new", "noexcept", "not", "nullptr", "operator", "or", "private", "protected", "public", "register",
    "reinterpret_cast", "requires", "return", "short", "signed", "sizeof", "static", "static_assert",
    "static_cast", "struct", "switch", "template", "this", "throw", "true", "try", "typedef", "typeid",
    "typename", "union", "unsigned", "using", "virtual", "void", "volatile", "while", "xor",
}
DECLARATION_BEFORE = {"auto", ">", "&", "&&", "*"}
BUILTIN_TYPES = {"bool", "char", "double", "float", "int", "long", "short", "signed", "unsigned", "auto"}
DECLARATION_AFTER = {"=", ";", ",", ")", "{", "(", ":", "[", "]"}
TYPE_KEYWORDS = {"struct", "class", "union", "enum"}
QUALIFIERS = {".", "->", "::"}


class Token:
    __slots__ = ("kind", "text", "line")

    def __init__(self, kind, text, line):
        self.kind, self.text, self.line = kind, text, line

    def key(self):
        if self.kind == "comment":
            return ("comment", " ".join(self.text.split()))
        if self.kind == "directive":
            return ("directive", " ".join(self.text.replace("\\\n", " ").split()))
        return (self.kind, self.text)


def at_line_start(text, position):
    start = text.rfind("\n", 0, position) + 1
    return not text[start:position].strip()


def tokens(text):
    found, position, line = [], 0, 1
    while position < len(text):
        if text[position] == "#" and at_line_start(text, position):
            match = DIRECTIVE.match(text, position)
            if not INCLUDE.match(match.group(0)):
                found.append(Token("directive", match.group(0), line))
        else:
            match = None
            for kind, scanner in SCANNERS:
                match = scanner.match(text, position)
                if match and match.end() > position:
                    if kind != "space":
                        found.append(Token(kind, match.group(0), line))
                    break
            else:
                match = re.compile(".", re.S).match(text, position)
                found.append(Token("other", match.group(0), line))
        line += match.group(0).count("\n")
        position = match.end()
    return found


def block_kind(toks, brace):
    for index in range(brace - 1, -1, -1):
        text = toks[index].text
        if text in (";", "{", "}"):
            return "block"
        if text in (")", "="):
            return "block"
        if text == "namespace" or (text == "extern" and index + 1 < brace and toks[index + 1].kind == "string"):
            return "ns"
        if text in TYPE_KEYWORDS:
            return "class"
    return "block"


def enclosures(toks):
    stacks, stack = [], []
    for index, token in enumerate(toks):
        stacks.append(tuple(stack))
        if token.text == "{":
            stack.append((index, block_kind(toks, index)))
        elif token.text == "}" and stack:
            stack.pop()
    return stacks


def closing_brace(toks, opening):
    depth = 0
    for index in range(opening, len(toks)):
        if toks[index].text == "{":
            depth += 1
        elif toks[index].text == "}":
            depth -= 1
            if depth == 0:
                return index
    return len(toks) - 1


def function_block(toks, stacks, index):
    for opening, kind in stacks[index]:
        if kind == "block":
            return opening, closing_brace(toks, opening)
    return None


def at_namespace_scope(stacks, index):
    return all(kind == "ns" for _, kind in stacks[index])


def matching_paren(toks, opening):
    depth = 0
    for index in range(opening, len(toks)):
        if toks[index].text == "(":
            depth += 1
        elif toks[index].text == ")":
            depth -= 1
            if depth == 0:
                return index
    return None


def cast_tokens(new, unmatched):
    explained = set()
    for start, token in enumerate(new):
        if token.text != "static_cast" or start not in unmatched:
            continue
        if start + 1 >= len(new) or new[start + 1].text != "<":
            continue
        close = next((n for n in range(start + 2, min(start + 8, len(new))) if new[n].text == ">"), None)
        if close is None or close + 1 >= len(new) or new[close + 1].text != "(":
            continue
        if " ".join(t.text for t in new[start + 2:close]) not in UNSIGNED_TYPES:
            continue
        end = matching_paren(new, close + 1)
        head = set(range(start, close + 2))
        if end is None or not head <= unmatched or end not in unmatched:
            continue
        before = new[start - 1].text if start > 0 else ""
        after = new[end + 1].text if end + 1 < len(new) else ""
        if before in BITWISE or after in BITWISE:
            explained |= head | {end}
    return explained


def suffixed(old, new):
    if old.kind != "number" or new.kind != "number" or "u" in old.text.lower():
        return False
    at = next((n for n, c in enumerate(new.text) if c in "uU"), None)
    return at is not None and new.text[:at] + new.text[at + 1:] == old.text


def bitwise_operand(toks, index):
    before = toks[index - 1].text if index > 0 else ""
    after = toks[index + 1].text if index + 1 < len(toks) else ""
    return before in BITWISE or after in BITWISE


def charred(old, new):
    if old.kind != "string" or new.kind != "char" or not old.text.startswith('"') or not new.text.startswith("'"):
        return False
    inner_old, inner_new = old.text[1:-1], new.text[1:-1]
    if (inner_old, inner_new) in (("'", "\\'"), ('\\"', '"')):
        return True
    return inner_old == inner_new and re.fullmatch(r"[^\\]|\\[\\'\"?abfnrtv0]", inner_old) is not None


def declares(toks, block, name):
    start, end = block
    for index in range(start, end + 1):
        if toks[index].text != name or qualified(toks, index):
            continue
        before = toks[index - 1]
        after = toks[index + 1].text if index + 1 < len(toks) else ""
        typed = (
            before.text in DECLARATION_BEFORE
            or before.text in BUILTIN_TYPES
            or (before.kind == "ident" and before.text not in KEYWORDS)
        )
        if typed and after in DECLARATION_AFTER:
            return True
        if binding_member(toks, index):
            return True
    return False


def binding_member(toks, index):
    position = index - 1
    while position >= 0 and (toks[position].kind == "ident" or toks[position].text == ","):
        position -= 1
    if position < 1 or toks[position].text != "[":
        return False
    return toks[position - 1].text in ("auto", "&", "&&")


def rename_problems(old, stacks, renames, path):
    problems = []
    by_name = {}
    for index, new_name in renames:
        by_name.setdefault((function_block(old, stacks, index), old[index].text, new_name), []).append(index)
    for (block, name, new_name), indices in by_name.items():
        where = f"{path}:{old[indices[0]].line}"
        if block is None:
            problems.append(f"{where}: renames {name} to {new_name} outside any function, so it is not a local name")
            continue
        start, end = block
        uses = {n for n in range(start, end + 1) if old[n].text == name and old[n].kind == "ident" and not qualified(old, n)}
        if any(qualified(old, n) for n in indices):
            problems.append(f"{where}: renames {name} to {new_name} where it names a member or a qualified name")
        elif uses != set(indices):
            problems.append(f"{where}: renames {name} to {new_name} in only some of its uses in the function")
        elif any(old[n].text == new_name and not qualified(old, n) for n in range(start, end + 1)):
            problems.append(f"{where}: renames {name} to {new_name}, a name the function already uses")
        elif not declares(old, block, name):
            problems.append(f"{where}: renames {name} to {new_name}, but the function does not declare {name}")
    return problems


def qualified(toks, index):
    return index > 0 and toks[index - 1].text in QUALIFIERS


def definitions(span):
    found, start, depth = [], 0, 0
    for index, token in enumerate(span):
        if token.text in "([{":
            depth += 1
        elif token.text in ")]}":
            depth -= 1
            if depth == 0 and token.text == "}" and not (index + 1 < len(span) and span[index + 1].text == ";"):
                found.append(span[start:index + 1])
                start = index + 1
        elif token.text == ";" and depth == 0:
            found.append(span[start:index + 1])
            start = index + 1
    return found, span[start:]


def defined_name(definition):
    texts = [token.text for token in definition]
    if "namespace" in texts[:2]:
        return None
    for index, token in enumerate(definition):
        if token.text in TYPE_KEYWORDS:
            following = [t for t in definition[index + 1:] if t.text not in ("class", "struct")]
            return following[0].text if following and following[0].kind == "ident" else None
        if token.text in ("(", "=", "{", ";", "["):
            before = definition[index - 1] if index > 0 else None
            if before is None or before.kind != "ident" or before.text in KEYWORDS:
                return None
            return before.text
    return None


def gtest_case(definition):
    return len(definition) > 1 and definition[0].text in GTEST_MACROS and definition[1].text == "("


def removal_problems(old, stacks, start, end, path, referenced):
    tried = []
    for shift_start, shift_end in slides(old, start, end):
        found = removal_at(old, stacks, shift_start, shift_end, path, referenced)
        if not found:
            return []
        tried.append(found)
    named = [found for found in tried if all("still occurs" in problem for problem in found)]
    return (named or tried)[0]


def slides(old, start, end):
    low = start
    while low > 0 and old[low - 1].key() == old[low - 1 + end - start].key():
        low -= 1
    high = start
    while high + end - start < len(old) and old[high].key() == old[high + end - start].key():
        high += 1
    return [(n, n + end - start) for n in range(low, high + 1)]


def removal_at(old, stacks, start, end, path, referenced):
    where = f"{path}:{old[start].line}"
    if not at_namespace_scope(stacks, start):
        return [f"{where}: removes code inside a function or type, not a whole definition"]
    found, rest = definitions(old[start:end])
    if rest or not found:
        return [f"{where}: removes tokens that are not whole definitions"]
    problems = []
    for definition in found:
        if gtest_case(definition):
            continue
        name = defined_name(definition)
        if name is None:
            problems.append(f"{where}: removes a definition whose name cannot be read")
        elif referenced(name):
            problems.append(f"{where}: removes {name}, whose name still occurs elsewhere in the repository")
    return problems


def problems(old_text, new_text, path="file", referenced=lambda name: True):
    old, new = tokens(old_text), tokens(new_text)
    matcher = difflib.SequenceMatcher(None, [t.key() for t in old], [t.key() for t in new], autojunk=False)
    opcodes = matcher.get_opcodes()
    unmatched = {j for tag, _, _, j1, j2 in opcodes if tag != "equal" for j in range(j1, j2)}
    casts = cast_tokens(new, unmatched)
    stacks = enclosures(old)
    found, renames = [], []
    for tag, i1, i2, j1, j2 in opcodes:
        if tag == "equal":
            continue
        added = [j for j in range(j1, j2) if j not in casts]
        line = old[i1].line if i1 < len(old) else (old[-1].line if old else 1)
        where = f"{path}:{line}"
        if i1 == i2:
            if added:
                found.append(f"{where}: adds {' '.join(new[j].text for j in added[:8])}")
            continue
        if not added:
            found += removal_problems(old, stacks, i1, i2, path, referenced)
            continue
        if len(added) != i2 - i1:
            shown_old = " ".join(t.text for t in old[i1:min(i2, i1 + 8)])
            shown_new = " ".join(new[j].text for j in added[:8])
            found.append(f"{where}: changes {shown_old} into {shown_new}")
            continue
        for index, j in zip(range(i1, i2), added):
            before, after = old[index], new[j]
            here = f"{path}:{before.line}"
            if before.key() == after.key():
                continue
            if before.kind == "ident" and after.kind == "ident" and before.text not in KEYWORDS and after.text not in KEYWORDS:
                renames.append((index, after.text))
            elif suffixed(before, after):
                if not bitwise_operand(old, index):
                    found.append(f"{here}: adds a U suffix to {before.text}, which is not an operand of a bitwise or shift operator")
            elif not charred(before, after):
                found.append(f"{here}: changes {before.text} into {after.text}")
    return found + rename_problems(old, stacks, renames, path)


def file_definitions(span, internal=False):
    found, rest = definitions(span)
    flat = []
    for definition in found:
        texts = [token.text for token in definition]
        if texts[:2] == ["using", "namespace"]:
            continue
        if texts[0] == "namespace" and texts[-1] == "}" and "{" in texts:
            opening = texts.index("{")
            inner, inner_rest = file_definitions(definition[opening + 1:-1], internal or opening == 1)
            flat += inner
            rest += inner_rest
            continue
        flat.append((definition, internal or texts[0] == "static"))
    return flat, rest


def forward_declaration(definition):
    texts = [token.text for token in definition]
    return texts[0] in TYPE_KEYWORDS and texts[-1] == ";" and "{" not in texts


def named_through(definition, name):
    for index in range(1, len(definition)):
        if definition[index].text == name and definition[index - 1].text == "::":
            qualifier = definition[index - 2] if index > 1 else None
            return qualifier.text if qualifier is not None and qualifier.kind == "ident" else None
    return name


def deletion_problems(path, text, named_in):
    found = []
    if named_in(posixpath.basename(path), *CPP_PATHS, *BUILD_PATHS):
        found.append(f"{path}: the commit deletes the file, but a file it keeps still names {posixpath.basename(path)}")
    toks = [token for token in tokens(text) if token.kind not in ("comment", "directive")]
    held, rest = file_definitions(toks)
    if rest:
        found.append(f"{path}:{rest[0].line}: the commit deletes the file, which holds tokens that are not whole definitions")
    for definition, internal in held:
        if internal or gtest_case(definition) or forward_declaration(definition):
            continue
        name = defined_name(definition)
        name = named_through(definition, name) if name is not None else None
        where = f"{path}:{definition[0].line}"
        if name is None:
            found.append(f"{where}: the commit deletes the file, which holds a definition whose name cannot be read")
        elif named_in(name, *CPP_PATHS):
            found.append(f"{where}: the commit deletes the file, which defines {name}, a name a C++ file it keeps still uses")
    return found


def build_line_problems(path, old_text, new_text, deleted):
    base = posixpath.dirname(path)
    named = set()
    for gone in deleted:
        named.add(posixpath.relpath(gone, base))
        if posixpath.dirname(gone) == base:
            named.add(posixpath.splitext(posixpath.basename(gone))[0])
    old, new = old_text.splitlines(), new_text.splitlines()
    found = []
    for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(None, old, new, autojunk=False).get_opcodes():
        if tag == "equal":
            continue
        if tag != "delete":
            found.append(f"{path}:{i1 + 1}: changes or adds {' | '.join(new[j1:j2])[:120]}, not only a line naming a deleted file")
            continue
        for index in range(i1, i2):
            line = old[index]
            body = BUILD_COMMAND.sub("", line, count=1) if line.rstrip().endswith(")") else line
            words = body.strip().removesuffix(")").split()
            if not words or not all(word in named for word in words):
                found.append(f"{path}:{index + 1}: removes {line.strip()!r}, which names more than files the commit deletes")
    return found


def staged_problems(root):
    status = rules.git(root, "diff", "--cached", "--name-status", "--no-renames")

    def named_in(name, *pathspecs):
        found = rules.git(root, "grep", "--cached", "-w", "-F", "-l", "-e", name, "--", *pathspecs, no=1)
        return found is not None and bool(found.strip())

    def referenced(name):
        return named_in(name)

    entries = [line.partition("\t") for line in status.splitlines()]
    deleted = {path for state, _, path in entries if state == "D"}
    found = []
    for state, _, path in entries:
        if not path.startswith(citations.CHANGE_SCOPE):
            continue
        if state == "D" and path.endswith(CPP_SUFFIXES):
            found += deletion_problems(path, rules.git(root, "show", f"HEAD:{path}"), named_in)
            continue
        if state == "M" and posixpath.basename(path) == "CMakeLists.txt":
            old_text = rules.git(root, "show", f"HEAD:{path}")
            new_text = rules.git(root, "show", f":{path}")
            found += build_line_problems(path, old_text, new_text, deleted)
            continue
        if state != "M":
            verb = {"A": "adds", "D": "deletes"}.get(state, "changes the mode or type of")
            found.append(f"{path}: the commit {verb} the file, which is not a mechanical change")
            continue
        if not path.endswith(CPP_SUFFIXES):
            found.append(f"{path}: only C++ sources and headers can change mechanically")
            continue
        old_text = rules.git(root, "show", f"HEAD:{path}")
        new_text = rules.git(root, "show", f":{path}")
        found += problems(old_text, new_text, path, referenced)
    return found


def main():
    if len(sys.argv) != 3:
        print(__doc__.strip().splitlines()[2], file=sys.stderr)
        return 2
    with open(sys.argv[1], encoding="utf-8", errors="replace") as before, open(sys.argv[2], encoding="utf-8", errors="replace") as after:
        found = problems(before.read(), after.read(), sys.argv[2], lambda name: False)
    for problem in found:
        print(problem)
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
