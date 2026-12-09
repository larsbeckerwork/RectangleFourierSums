"""Check that every imported module in Statements.lean is a Mathlib submodule.

Handles ordinary/public imports, several modules on one import command, and
multiline imports. Lean comments and strings do not count as import commands.
Module paths must use ordinary ASCII spelling; quoted or Unicode spellings
are rejected rather than silently omitted from the check.
"""
from pathlib import Path
import argparse
import re
import sys


MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
COMMANDS = {
    'abbrev', 'attribute', 'axiom', 'builtin_initialize', 'class', 'declare_syntax_cat',
    'def', 'deriving', 'elab', 'end', 'example', 'export', 'infix', 'infixl', 'infixr',
    'import', 'inductive', 'initialize', 'instance', 'lemma', 'local', 'macro',
    'macro_rules', 'meta', 'module', 'mutual', 'namespace', 'noncomputable', 'notation',
    'opaque', 'open', 'postfix', 'prefix', 'prelude', 'private', 'protected', 'public',
    'scoped', 'section', 'set_option', 'structure', 'syntax', 'theorem', 'unsafe',
    'variable', 'variables',
}


def tokens(source: str) -> list[str]:
    """Discard comments and string literals before inspecting import commands."""
    result = []
    i = 0
    while i < len(source):
        if source.startswith('--', i):
            end = source.find('\n', i)
            i = len(source) if end == -1 else end + 1
        elif source.startswith('/-', i):
            depth = 1
            i += 2
            while i < len(source) and depth:
                if source.startswith('/-', i):
                    depth += 1
                    i += 2
                elif source.startswith('-/', i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth:
                raise ValueError('Unterminated Lean block comment')
        elif source[i] == '"':
            i += 1
            while i < len(source) and source[i] != '"':
                i += 2 if source[i] == '\\' else 1
            if i >= len(source):
                raise ValueError('Unterminated Lean string literal')
            i += 1
        elif source[i].isspace():
            i += 1
        else:
            match = re.match(r"[A-Za-z_][A-Za-z0-9_'.]*|[^\s]", source[i:])
            assert match is not None
            result.append(match.group())
            i += len(match.group())
    return result


def mathlib_imports(source: str) -> list[str]:
    parts = tokens(source)
    imports = []
    for i, part in enumerate(parts):
        if part != 'import':
            continue
        modules = []
        for item in parts[i + 1:]:
            if item in COMMANDS:
                break
            if not MODULE.fullmatch(item):
                if not item.isascii() or item[0].isalnum() or item[0] == '_':
                    raise ValueError(f'Unsupported module syntax in import command: {item!r}')
                break
            modules.append(item)
        if not modules:
            raise ValueError('Import command without a module name')
        imports.extend(modules)
    if not imports:
        raise ValueError('Statements.lean has no imports')
    bad = [name for name in imports if not name.startswith('Mathlib.')]
    if bad:
        raise ValueError(f'Unexpected imports in Statements.lean: {bad}')
    return imports


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parents[1])
    args = parser.parse_args()
    path = args.root / 'RectangleFourierSum' / 'Statements.lean'
    try:
        imports = mathlib_imports(path.read_text(encoding='utf-8'))
    except (OSError, ValueError) as error:
        print(error, file=sys.stderr)
        return 1
    print('Statements.lean imports only Mathlib:', ', '.join(imports))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
