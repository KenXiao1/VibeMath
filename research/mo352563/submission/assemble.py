#!/usr/bin/env python3
# Concatenate the VibeMath modules into the single file LeftToSolve checks.
# Usage: python3 assemble.py <repo root> <output file> [first import line]
import re
import sys
from pathlib import Path

root, out = Path(sys.argv[1]), Path(sys.argv[2])
first = sys.argv[3] if len(sys.argv) > 3 else 'import OMAStatements.S_mo_352563'
ORDER = ['Lower', 'Upper', 'Reflection', 'Fibers', 'Packing', 'Sections', 'Tent', 'Frame',
         'Shrink', 'ThinMotion', 'ThinTriangle', 'Thin', 'Construct', 'Polygon', 'Glide',
         'Rotate', 'Reflect', 'Strict']
HEADER = '''/-!
# No worst triangle: a disproof of MathOverflow 352563

Two congruent convex pieces, the second the image of the first under an isometry, are
packed in a triangle with disjoint interiors. The statement asks for a best packing in
every triangle together with a triangle whose best coverage is smallest. No such worst
triangle exists. With `d = (1 + 2 sqrt 2) / 7` and `cutoff = 2 / (1 + 2 d)`:

* every triangle has a packing covering strictly more than `cutoff` (`VibeMath.strict`):
  a reflection in a perpendicular of the longest side, a glide along an angle bisector
  at either end of the middle side, or a rotation by the angle at a vertex;
* thin triangles admit no packing covering more than `cutoff + ε` (`VibeMath.thin`).

So the infimum of the best coverage, `cutoff`, is not attained.
-/
'''
parts = [first, '', HEADER]
for name in ORDER:
    text = (root / 'VibeMath' / f'{name}.lean').read_text(encoding='utf-8')
    keep = []
    for line in text.splitlines():
        s = line.strip()
        if s == 'module' or s.startswith('public import ') or s.startswith('import '):
            continue
        if s == '@[expose] public section':
            continue
        keep.append(line.rstrip())
    body = '\n'.join(keep).strip('\n')
    body = re.sub(r'\n{3,}', '\n\n', body)
    parts.append(f'-- From VibeMath/{name}.lean\n\n{body}\n')
parts.append('''theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352563.main) :=
  VibeMath.disproof
''')
code = '\n'.join(parts)
assert '"' not in code, 'double quote in the submission'
out.write_text(code, encoding='utf-8')
print(f'{out}: {len(code.encode())} bytes, {code.count(chr(10))} lines')
