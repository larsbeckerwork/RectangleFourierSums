"""Verify every raw LF SHA-256 digest in Upstream/SOURCE-*.json.

Root `.gitattributes` preserves LF checkout bytes for `Upstream/**` on all
platforms; this checker verifies raw file bytes without normalization and also
ensures no untracked Lean or license files appear in `Upstream/` outside the
source records.
"""
from pathlib import Path, PurePosixPath
import argparse
import hashlib
import json
import re
import sys


RECORDS = ('SOURCE-carleson.json', 'SOURCE-carlesonLT.json')


def verify(root: Path) -> list[tuple[str, int]]:
    upstream = root / 'Upstream'
    results = []
    errors = []
    recorded: set[str] = set()

    for record_name in RECORDS:
        record = upstream / record_name
        data = json.loads(record.read_text(encoding='utf-8'))
        files = data['files']
        if not isinstance(files, dict) or not files:
            raise ValueError(f'{record}: expected a nonempty files mapping')
        for rel, expected in files.items():
            if (PurePosixPath(rel).is_absolute() or '..' in PurePosixPath(rel).parts
                    or '\\' in rel):
                raise ValueError(f'{record}: invalid relative path {rel!r}')
            if not isinstance(expected, str) or not re.fullmatch(r'[0-9a-f]{64}', expected):
                raise ValueError(f'{record}: invalid lowercase SHA-256 for {rel}')
            recorded.add(rel)
            path = upstream / rel
            try:
                actual = hashlib.sha256(path.read_bytes()).hexdigest()
            except OSError as error:
                errors.append(f'{record_name}: Upstream/{rel}: {error}')
                continue
            if actual != expected:
                errors.append(f'{record_name}: hash mismatch for Upstream/{rel}: '
                              f'{actual} != {expected}')
        results.append((record_name, len(files)))

    for path in sorted(upstream.rglob('*')):
        if not path.is_file():
            continue
        rel = path.relative_to(upstream).as_posix()
        if rel in RECORDS:
            continue
        if rel not in recorded:
            errors.append(f'Upstream/{rel}: file not listed in any SOURCE-*.json record')

    if errors:
        raise ValueError('\n'.join(errors))
    return results


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parents[1])
    args = parser.parse_args()
    try:
        results = verify(args.root)
    except (OSError, KeyError, ValueError) as error:
        print(error, file=sys.stderr)
        return 1
    for record_name, count in results:
        print(f'Upstream/{record_name}: {count} files verified')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
