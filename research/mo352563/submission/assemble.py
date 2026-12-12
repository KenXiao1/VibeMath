#!/usr/bin/env python3
"""Build the single-file proof checked by LeftToSolve from the local Lean modules."""
import argparse
import re
from pathlib import Path

# Retain the original order so that --disproof-only reproduces the shorter proof.
DISPROOF_ORDER = [
    'Lower', 'Upper', 'Reflection', 'Fibers', 'Packing', 'Sections', 'Tent', 'Frame',
    'Shrink', 'ThinMotion', 'ThinTriangle', 'Thin', 'Construct', 'Polygon', 'Glide',
    'Rotate', 'Reflect', 'Strict',
]
SHORT_HEADER = '''/-!
# No worst triangle: a disproof of MathOverflow 352563

Two congruent convex pieces, the second the image of the first under an isometry, are
packed in a triangle with disjoint interiors. The statement asks for a best packing in
every triangle together with a triangle whose best coverage is smallest. No such worst
triangle exists. With `d = (1 + 2 sqrt 2) / 7` and `cutoff = 2 / (1 + 2 d)`:

* every triangle has a packing covering strictly more than `cutoff` (`VibeMath.strict`):
  a reflection in a perpendicular of the longest side, a glide along an angle bisector
  at either end of the middle side, or a rotation through half the angle at a vertex;
* thin triangles admit no packing covering more than `cutoff + ε` (`VibeMath.thin`).

So the infimum of the best coverage, `cutoff`, is not attained.
-/
'''

HEADER = '''/-!
# An optimal packing for every triangle and the unattained infimum

The statement in MathOverflow 352563 asks for a best packing in every triangle
and a triangle where the best coverage is smallest. The first request is
possible, the second impossible. See `VibeMath.solution` for both conclusions.

* `VibeMath.MixedArea.maximizingPair` constructs an optimizer by a finite search
  over directions and weights. It uses support functions, Brunn–Minkowski,
  seven face systems and polynomial sign projection on twelve closed charts.
  The output consists of two convex hulls with coordinates algebraic over the
  input field. `VibeMath.optimal_hulls` compares the sum of the two areas with
  every pair of congruent convex regions, including nonclosed competitors.
* The sharp infimum is (18 - 8 sqrt 2) / 7. Reflection, glide reflection or a
  rotation through half a vertex angle gives strictly more for each triangle.
  A family of thin triangles approaches this bound.

The final theorem refutes the exact upstream conjunction using both results.
-/
'''


def assemble(root: Path, first: str, disproof_only: bool) -> str:
    parts = [first, '', SHORT_HEADER if disproof_only else HEADER]
    # The first line imports the real upstream statement in place of the local copy.
    seen = {'Mathlib', 'VibeMath.Statement'}

    def include(module: str) -> None:
        if module in seen:
            return
        if not re.fullmatch(r'VibeMath(?:\.\w+)+', module):
            raise ValueError(f'unexpected dependency: {module}')
        seen.add(module)
        path = Path(*module.split('.')).with_suffix('.lean')
        keep = []
        for line in (root / path).read_text(encoding='utf-8').splitlines():
            # Only remove commands at column zero. An indented "module" is a tactic.
            if line in {'module', '@[expose] public section'}:
                continue
            if line.startswith(('public import ', 'import ')):
                include(line.split('import ', 1)[1].strip())
                continue
            keep.append(line.rstrip())
        body = re.sub(r'\n{3,}', '\n\n', '\n'.join(keep).strip('\n'))
        parts.append(f'-- From {path.as_posix()}\n\n{body}\n')

    for name in DISPROOF_ORDER:
        include(f'VibeMath.{name}')
    if not disproof_only:
        include('VibeMath.Solution')
    proof = 'disproof' if disproof_only else 'disproof_of_solution'
    parts.append(f'''theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352563.main) :=
  VibeMath.{proof}
''')
    code = '\n'.join(parts)
    if '"' in code:
        raise ValueError('double quote in the submission')
    return code


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', type=Path)
    parser.add_argument('out', type=Path)
    parser.add_argument('first', nargs='?', default='import OMAStatements.S_mo_352563')
    parser.add_argument('--disproof-only', action='store_true',
                        help='omit the fixed-triangle solution and use the shorter disproof')
    args = parser.parse_args()
    code = assemble(args.root, args.first, args.disproof_only)
    args.out.write_text(code, encoding='utf-8')
    print(f'{args.out}: {len(code.encode())} bytes, {code.count(chr(10))} lines')


if __name__ == '__main__':
    main()
