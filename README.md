# Alpöge–Anonymous–Claude Lean proofs (unofficial mirror)

This is an unmodified mirror of the Lean source posted on Andrew Sutherland's page
[Verification of the Alpöge–Anonymous–Claude Lean proofs](https://math.mit.edu/~drew/alpoge-anon-claude/).

**The proofs are not my work.** Credit belongs to [Levent Alpöge](https://alpo.ge/), an anonymous
collaborator, and Claude. The verification is Andrew Sutherland's. This repository is not affiliated
with or endorsed by any of them.

## Where the files come from

- On 7 December 2026 Alpöge published 41 Lean statements without proofs:
  [statements_only.tar.gz](https://alpo.ge/statements_only.tar.gz).
- On 12 December 2026 Alpöge sent Sutherland the Lean proofs, as reported by
  [Scientific American](https://www.scientificamerican.com/article/anthropics-game-changing-math-results-verified-by-independent-mathematician/).
- Sutherland posted the files as received, as
  [14 tarballs](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html).
  This mirror was made from those tarballs on 14 December 2026.

## What is here

| Path | Content |
|---|---|
| `Arithmetic/` | the 14 tarballs unpacked together: 15 Lean projects, 100,526 files, unchanged |
| `tarballs.sha256` | Sutherland's SHA-256 list for the tarballs |
| [Releases](../../releases) | the 14 original tarballs |

All 14 tarballs matched `tarballs.sha256`, and every file under `Arithmetic/` was compared with
the tarballs and is identical. To check downloaded tarballs: `shasum -a 256 -c tarballs.sha256`.

## Projects

| Project | Statements, or parts of them, proved in it |
|---|---|
| [`project-01`](Arithmetic/project-01) | `BombieriLangConjecture`, `LangSilvermanConjecture`, `ShafarevichVarieties`, `SzpiroConjectureSharp`, `TorsionConjecture` |
| [`project-02`](Arithmetic/project-02) | `AbcInequalityRelative`, `BogomolovMiyaokaYau`, `EffectiveFaltings`, `EffectiveShafarevich`, `SharpMordellConjecture` |
| [`project-03`](Arithmetic/project-03) | `EffectiveMordell`, `EffectiveMordellSharp`, `EffectiveRidout`, `ErdosSzemeredi`, `FueterPolyaExplicit`, `HeightConjecture`, `SkolemPositivity`, `SkolemProblem`, `UniformMordellCountSharp` |
| [`project-04`](Arithmetic/project-04) | `BombieriLangHeights`, `BombieriLangHypersurface`, `SerreUniformityQuestion`, `UniformBombieriLang` |
| [`project-05`](Arithmetic/project-05) | `BombieriLangConjecture`, `BombieriLangHeights`, `EffectiveFaltingsCosets`, `FueterPolyaConjecture`, `SzpiroConjecture` |
| [`project-06`](Arithmetic/project-06) | `EffectiveMordellSharp`, `SerreUniformityQuestion`, `VojtaConjecture` |
| [`project-07`](Arithmetic/project-07) | `FueterPolyaConjecture`, `PolynomialValues`, `SerreUniformityQuestion` |
| [`project-08`](Arithmetic/project-08) | `SerreUniformityQuestion`, `UniformMordellCount`, `UniformMordellCountSharp` |
| [`project-09`](Arithmetic/project-09) | `BombieriLangHeights` |
| [`project-10`](Arithmetic/project-10) | `SzpiroConjecture`, `SzpiroConjectureSharp` |
| [`project-11`](Arithmetic/project-11) | `AbcInequalityRationals`, `ClassGroupsAndFields`, `EffectiveRoth`, `EffectiveSubspace`, `MordellPlaneCurves` |
| [`project-12`](Arithmetic/project-12) | `FourTermEquation` |
| [`project-13`](Arithmetic/project-13) | `AbcInequalityFields`, `AbcInequalityRelative` |
| [`project-zeros`](Arithmetic/project-zeros) | `ArtinHolomorphy`, `DedekindConjecture`, `ExtendedRiemannHypothesis` |
| [`project-zilber-pink`](Arithmetic/project-zilber-pink) | `ZilberPinkConjecture`, `ZilberPinkHeights` |

In each project the statements and the final theorems are in `src/Statements/`.

## Verification status

Sutherland reports that all 41 published statements pass every check that finished, that the proofs use
only Lean's three standard axioms, and that some checkers reached limits of their own on some targets
without rejecting anything. Sutherland also notes that whether the statements say what is intended is a
separate question that these checks do not settle. See
[the verification page](https://math.mit.edu/~drew/alpoge-anon-claude/) for results and logs.

Nothing has been built or checked independently for this mirror.

## Building

Each project is a separate Lake package pinned to Lean v4.34.1 and Mathlib `d13f23b7`. In a project folder:

```bash
lake exe cache get
lake build
```

The projects are large (3,175 to 13,128 modules each).

## Licence

The tarballs contain no licence, and none was found on the pages they come from. This mirror does not
grant one: rights in the Lean source remain with its authors.
