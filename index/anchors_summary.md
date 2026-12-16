# Anchor summary

- Proved files: 56
- Anchor occurrences: 431 (322 unique (readable-suffix, obfuscated) pairs)
- Readable-minus-obfuscated component count: {0: 1, 1: 430}
- Obfuscated roots: [('w439130', 284), ('w387988', 65), ('w351061', 24), ('w675311', 11), ('w341306', 8), ('w702762', 8), ('w630365', 7), ('w908563', 5), ('w403962', 5), ('w258468', 4), ('w872523', 3), ('w803620', 3), ('w848704', 2), ('w249175', 1), ('w920300', 1)]
- Leaf mappings seeded: 302; contested leaves: 1
- Prefix-path mappings seeded: 76; contested prefixes: 0
- Full-path conflicts after dropping statement root: 1

## Contested leaves (same obfuscated leaf, different readable leaves)

- `w330191` → ['cRel', 'kappa1'] (examples: ['EffectiveFaltingsCosets.Arithmetic.cRel = w439130.w330191', 'FueterPolyaConjecture.Arithmetic.kappa1 = w439130.w330191'])

## Contested prefixes

- none

## Role-contested ids (leaf name differs from namespace-component name)

- `v819083`: leaf ['Points'], namespace component ['PointBounds']
- `v992012`: leaf ['Bounded'], namespace component ['BoundedDegree']

## Preserved (non-obfuscated) leaves in anchors

- `bound` → ['bound']
- `ev` → ['evaluation']
- `ht` → ['absoluteLogHeight']
- `index` → ['index']
- `lhs` → ['leftHandSide']
- `move` → ['move']
- `subst` → ['subst']
- `val` → ['integerEvaluation', 'val']

## Interpretation

Suffix alignment (dropping the leading statement-root component) is exact for every
occurrence except `ExtendedRiemannHypothesis.Statement = w920300.w740790`, where the
lengths are equal and the root component itself aligns. Full obfuscated paths map to a
unique readable suffix in all cases after that drop except `w439130.w330191`
(`Arithmetic.cRel` vs `Arithmetic.kappa1`). Leaf ids are reused across
namespaces (e.g. `w186652` = `Ground` under two different parents). One leaf is contested
as a leaf (`w330191`: `cRel` vs `kappa1`), and two ids are role-contested (`v992012`: leaf
`Bounded` vs namespace `BoundedDegree`; `v819083`: leaf `Points` vs namespace `PointBounds`):
full-path mappings remain exact even where the bare leaf/component is contested, so
path-keyed `maps/namespaces.json` entries are authoritative over leaf-keyed
`maps/symbols.json` entries for those ids, and a future renamer must disambiguate them by
full path / position, not by leaf alone.
