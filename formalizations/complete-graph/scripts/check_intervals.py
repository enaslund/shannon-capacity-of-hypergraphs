"""Compare the explicit Lean intervals with the CSV and the audited theorem list."""

import csv
from decimal import Decimal
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
CONFIG = json.loads((ROOT / 'comparator.json').read_text())


def check_intervals():
    with (ROOT / 'bounds.csv').open(newline='') as file:
        rows = list(csv.DictReader(file))
    if [int(r['n']) for r in rows] != list(range(4, 513)):
        raise ValueError('Expected one row per alphabet from 4 through 512')

    challenge = ROOT.joinpath(*CONFIG['challenge_module'].split('.')).with_suffix('.lean')
    source = challenge.read_text()
    names = ['Shannon.Complete.' + n for n in re.findall(r'^theorem (\S+)', source, re.M)]
    if names != CONFIG['theorem_names']:
        raise ValueError('The challenge and comparator theorem lists differ')
    audited = set(re.findall(r'^#print axioms (\S+)', (ROOT / 'Audit.lean').read_text(), re.M))
    if missing := set(names) - audited:
        raise ValueError(f'Unaudited comparison targets: {sorted(missing)}')

    pattern = r'^theorem interval_(\d+) : ([\d.]+) < k \1 ∧ k \1 < ([\d.]+) := sorry$'
    intervals = {int(n): (Decimal(x), Decimal(y)) for n, x, y in re.findall(pattern, source, re.M)}
    if set(intervals) != {*range(4, 27), 30, 32, 40, 48, 50, 64, 100, 128, 256, 512}:
        raise ValueError('Unexpected set of explicit intervals')
    for n, endpoints in intervals.items():
        row = rows[n - 4]
        if endpoints != (Decimal(row['strict_lower']), Decimal(row['strict_upper'])):
            raise ValueError(f'Challenge and CSV disagree at n = {n}')
    print(f'Checked {len(intervals)} explicit intervals and {len(names)} comparison targets.')


if __name__ == '__main__':
    check_intervals()
