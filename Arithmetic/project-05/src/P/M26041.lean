module
public import P.M22568

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module

def w865801 (m : ℕ) : ℕ := 36 * m + 40

def w108976 (m : ℕ) : ℕ := 3 * m + 7

def w441935 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (x y : ℤ), x ^ 3 ≠ y ^ 2 →
    |(x : ℝ)| ≤ C m * |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| ^ (2 + 1 / ((m : ℝ) + 1))

def w776987 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (x y : ℤ), x ^ 3 ≠ y ^ 2 → w102580 x y →
    ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ≤
      C m * (w537826 x (x ^ 3 - y ^ 2) : ℝ) ^ (6 + 1 / ((m : ℝ) + 1))

def w846558 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → w588313 W →
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) ≤
      C m * (w445573 W : ℝ) ^ (6 + 1 / ((m : ℝ) + 1))

def w125911 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → w588313 W →
    (|W.Δ| : ℝ) ≤ C m * (w445573 W : ℝ) ^ (6 + 1 / ((m : ℝ) + 1))

def w483244 (B : ℕ → ℕ) : Prop :=
  ∀ (X : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → w588313 W → w445573 W ≤ X →
    W.c₄.natAbs ≤ B X ∧ W.c₆.natAbs ≤ B X ∧ W.Δ.natAbs ≤ B X

def w892392 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → w588313 W →
    w217776 W ≤ (1 / 2 + 1 / ((m : ℝ) + 1)) * log (w445573 W) + C m

def w852817 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → w588313 W →
    (w445573 W : ℝ) ^ (-(1 / 2 + 1 / ((m : ℝ) + 1))) ≤
        C m * w822358 (W.map (Int.castRingHom ℝ)) ∧
      ∀ L : PeriodPair, w266749 (W.map (Int.castRingHom ℂ)) L → ∀ ω ∈ L.lattice, ω ≠ 0 →
        (w445573 W : ℝ) ^ (-(1 / 2 + 1 / ((m : ℝ) + 1))) ≤ C m * ‖ω‖

def w181486 (C : ℕ → ℕ) : Prop :=
  ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → w588313 W →
    ((∏ p ∈ W.Δ.natAbs.primeFactors, (W.Δ.natAbs.factorization p + 1) : ℕ) : ℝ) ≤
      C m * (w445573 W : ℝ) ^ (1 / ((m : ℝ) + 1))

def w949697 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      w072606 W ≤
        (6 + 1 / ((m : ℝ) + 1)) * w372971 W + A d m * (1 + log |(discr F : ℝ)|)

def w651363 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      ht (w420111 W) ≤
        (6 + 1 / ((m : ℝ) + 1)) * w372971 W + A d m * (1 + log |(discr F : ℝ)|)

def w482761 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      w072606 W ≤
        (6 + 1 / ((m : ℝ) + 1)) * (w372971 W + log |(discr F : ℝ)| / d) + C d m

def w547942 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      ht (w420111 W) ≤
        (6 + 1 / ((m : ℝ) + 1)) * (w372971 W + log |(discr F : ℝ)| / d) + C d m

def w226850 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      w021869 W ≤
        (6 + 1 / ((m : ℝ) + 1)) * w372971 W + A d m * (1 + log |(discr F : ℝ)|)

def w405191 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      w021869 W ≤
        (6 + 1 / ((m : ℝ) + 1)) * (w372971 W + log |(discr F : ℝ)| / d) + C d m

def w948411 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      w462850 W ≤
        (1 / 2 + 1 / ((m : ℝ) + 1)) * w372971 W + A d m * (1 + log |(discr F : ℝ)|)

def w336582 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
      w462850 W ≤
        (1 / 2 + 1 / ((m : ℝ) + 1)) * (w372971 W + log |(discr F : ℝ)| / d) + C d m

def w545094 (B : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (W : WeierstrassCurve F), W.Δ ≠ 0 →
      (∀ v ∉ S, w029572 v W = 0) →
        ht (w420111 W) ≤ 14 * (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d +
          B d * (1 + log |(discr F : ℝ)|)

def w005530 (K : ℕ → ℕ) (m : ℕ) : ℕ := max (K (w865801 m)) 1 ^ 3

def w802433 (K : ℕ → ℕ) (m : ℕ) : ℕ := max (K (w865801 m)) 1 ^ 7

def w746527 (K : ℕ → ℕ) (m : ℕ) : ℕ := 6 ^ 12 * 36 ^ 7 * max (K (w865801 m)) 1 ^ 7

def w525256 (K : ℕ → ℕ) (X : ℕ) : ℕ := w746527 K 0 * X ^ 7

def w326222 (K : ℕ → ℕ) (m : ℕ) : ℕ := 2 * max (K (w108976 m)) 1 + 8

def w235752 (K : ℕ → ℕ) (m : ℕ) : ℕ := 3888 * max (K (w108976 m)) 1 ^ 2

def w896192 (K : ℕ → ℕ) (m : ℕ) : ℕ :=
  (14 * m + 14) ^ 2 ^ (7 * m + 7) * w746527 K 0

def w923415 (A : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 7 * (A d (w865801 m) + 12)

def w155440 (C : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 7 * C d (w865801 m) + 72

def w400058 (A : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 2 * (A d (w108976 m) + 12)

def w816832 (C : ℕ → ℕ → ℕ) (d m : ℕ) : ℕ := 2 * C d (w108976 m) + 15

def w570875 (A : ℕ → ℕ → ℕ) (d : ℕ) : ℕ := w923415 A d 0

end w387988
