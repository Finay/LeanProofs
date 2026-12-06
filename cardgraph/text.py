"""Pure text handling for Lean sources: comment stripping, import parsing,
name/statement validation and banned-token scanning. No Lean or DB access."""

from __future__ import annotations

import re
from dataclasses import dataclass

NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$")
RESERVED_PREFIXES = ("CG", "CGSol", "Theorems", "Definitions", "Solutions", "Checks")

# Tokens that can smuggle in unsoundness or meta-programming. Checked on
# comment-stripped text. The axiom check after compilation is the real
# backstop; this list fails fast and blocks escape hatches that axiom
# tracking cannot see (e.g. skipping the kernel).
BANNED = [
    (re.compile(r"\baxiom\b"), "axiom"),
    (re.compile(r"native_decide"), "native_decide"),
    (re.compile(r"ofReduceBool|ofReduceNat|reduceBool"), "reduceBool"),
    (re.compile(r"\bunsafe\b"), "unsafe"),
    (re.compile(r"\bextern\b"), "extern"),
    (re.compile(r"implemented_by"), "implemented_by"),
    (re.compile(r"\bpartial\b"), "partial"),
    (re.compile(r"#eval\b"), "#eval"),
    (re.compile(r"#exit\b"), "#exit"),
    (re.compile(r"\belab\b|\belab_rules\b"), "elab"),
    (re.compile(r"\bmacro\b|\bmacro_rules\b"), "macro"),
    (re.compile(r"\bsyntax\b"), "syntax"),
    (re.compile(r"\brun_cmd\b|\brun_tac\b|\brun_elab\b|\brun_meta\b"), "run_cmd"),
    (re.compile(r"\binitialize\b|\bbuiltin_initialize\b"), "initialize"),
    (re.compile(r"skipKernelTC|debug\.skip"), "debug.skipKernelTC"),
    (re.compile(r"^\s*prelude\b", re.M), "prelude"),
]
SORRY_RE = re.compile(r"\bsorry\b|\badmit\b")
DECL_RE = re.compile(
    r"\b(theorem|lemma|def|abbrev|instance|example|axiom|structure|class|inductive|opaque)\b"
)
IMPORT_LINE_RE = re.compile(r"^\s*(?:(?:public|meta|private)\s+)*import\s+(.+?)\s*$")
TRAILING_SORRY_RE = re.compile(r":=\s*by\s+sorry\s*$")
SCOPE_RE = re.compile(r"\b(namespace|section|end)\b")


def slug(name: str) -> str:
    return name.replace(".", "_")


def strip_comments(src: str) -> str:
    """Blank out comments (``--`` and nested ``/- -/``) and string-literal
    contents, keeping every newline so line numbers stay aligned."""
    out = []
    i, n, depth, in_str = 0, len(src), 0, False
    while i < n:
        c, nxt = src[i], src[i + 1] if i + 1 < n else ""
        if depth:
            if c == "/" and nxt == "-":
                depth += 1; out.append("  "); i += 2; continue
            if c == "-" and nxt == "/":
                depth -= 1; out.append("  "); i += 2; continue
            out.append("\n" if c == "\n" else " "); i += 1; continue
        if in_str:
            if c == "\\" and nxt:
                out.append("  "); i += 2; continue
            if c == '"':
                in_str = False; out.append('"'); i += 1; continue
            out.append("\n" if c == "\n" else " "); i += 1; continue
        if c == "/" and nxt == "-":
            depth = 1; out.append("  "); i += 2; continue
        if c == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" "); i += 1
            continue
        if c == '"':
            in_str = True
        out.append(c); i += 1
    return "".join(out)


@dataclass
class Header:
    imports: list[str]
    end_line: int  # index of the first line after the import block


def parse_header(src: str) -> Header:
    """Imports must open the file (Lean requires it). Returns the imported
    modules and the line index where the body starts."""
    lines = strip_comments(src).split("\n")
    imports: list[str] = []
    end = 0
    for idx, line in enumerate(lines):
        if not line.strip():
            continue
        m = IMPORT_LINE_RE.match(line)
        if not m:
            break
        imports.extend(m.group(1).split())
        end = idx + 1
    return Header(imports, end)


def banned_tokens(src: str) -> list[str]:
    s = strip_comments(src)
    return [label for rx, label in BANNED if rx.search(s)]


def has_sorry(src: str) -> bool:
    return bool(SORRY_RE.search(strip_comments(src)))


def validate_name(name: str) -> str | None:
    if not NAME_RE.match(name):
        return "name must be an ASCII Lean identifier like Foo.bar_baz"
    if name == "solution" or name.split(".")[0] in RESERVED_PREFIXES:
        return f"name {name!r} is reserved"
    return None


def validate_statement(name: str, statement: str) -> str | None:
    s = strip_comments(statement).strip()
    if not re.match(rf"^theorem\s+{re.escape(name)}(?![A-Za-z0-9_'.])", s):
        return f"statement must start with `theorem {name}`"
    if not TRAILING_SORRY_RE.search(s):
        return "statement must end with `:= by sorry`"
    if len(DECL_RE.findall(s)) != 1:
        return "statement must contain exactly one declaration"
    if len(SORRY_RE.findall(s)) != 1:
        return "`sorry` may appear only as the final `:= by sorry`"
    return None


def validate_preamble(preamble: str) -> str | None:
    s = strip_comments(preamble)
    body = "\n".join(s.split("\n")[parse_header(preamble).end_line:])
    if DECL_RE.search(body):
        return "preamble may not declare anything; publish definitions with `cg add-def`"
    if SCOPE_RE.search(body):
        return "preamble may not use namespace/section/end"
    if SORRY_RE.search(s):
        return "preamble may not contain sorry"
    return None


def statement_head(statement: str) -> str:
    """The statement with its trailing `:= by sorry` removed."""
    return TRAILING_SORRY_RE.sub("", statement.rstrip()).rstrip()


def module_allowed(module: str, prefixes: list[str]) -> bool:
    return any(module == p or module.startswith(p + ".") for p in prefixes)


def wrap_in_namespace(src: str, ns: str) -> str:
    """Put everything after the import block inside `namespace ns`."""
    lines = src.split("\n")
    end = parse_header(src).end_line
    head, body = lines[:end], lines[end:]
    return "\n".join(head + ["", f"namespace {ns}", ""] + body + ["", f"end {ns}", ""])


def insert_imports(src: str, extra: list[str]) -> str:
    lines = src.split("\n")
    end = parse_header(src).end_line
    return "\n".join(lines[:end] + [f"import {m}" for m in extra] + lines[end:])
