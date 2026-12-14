module
public import P.M22951

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped Classical

noncomputable def w605643 {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) : K :=
  ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄)

noncomputable def w413811 {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) : K :=
  ∑ k ∈ Finset.Ico 1 p,
    (10 * (k • T).xRep 0 ^ 3 + 2 * W.b₂ * (k • T).xRep 0 ^ 2 + 3 * W.b₄ * (k • T).xRep 0 + W.b₆)

noncomputable def w955988 {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) : WeierstrassCurve K where
  a₁ := W.a₁
  a₂ := W.a₂
  a₃ := W.a₃
  a₄ := W.a₄ - 5 * w605643 W p T / 2
  a₆ := W.a₆ - W.b₂ * w605643 W p T / 2 - 7 * w413811 W p T / 2

def w177429 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p →
      (w955988 W p T).Δ * (∏ k ∈ Finset.Ico 1 p, w526547 W ((k • T).xRep 0)) ^ 2 =
        W.Δ ^ p

def w266074 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p → ∀ k ∈ Finset.Ico 1 p, ∀ v : InfinitePlace L,
      v ((k • T).xRep 0 + W.b₂ / 12) ^ 6 ≤ (p : ℝ) ^ 12 * max (v W.c₄ ^ 3) (v W.c₆ ^ 2)

def w729082 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p → ∀ k ∈ Finset.Ico 1 p, ∀ v : FinitePlace L,
      (v (36 * (p : L) ^ 2) * v ((k • T).xRep 0 + W.b₂ / 12)) ^ 6 ≤ max (v W.c₄ ^ 3) (v W.c₆ ^ 2)

def w860664 : Prop :=
  w778656 → w113605 → w281037 → w177429

def w068451 : Prop :=
  w778656 → w113605 → w023566 → w266074

def w435353 : Prop :=
  w177429 → w266074 → w729082 → w845404

end w387988
