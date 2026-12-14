module
public import P.M77467
public import Mathlib.Computability.Partrec

@[expose] public section

namespace w387988

open Real

def w157527 (c : ℕ) : Prop :=
  ∀ A B x y : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
    ∀ H : ℝ, |(A : ℝ)| ≤ H → |(B : ℝ)| ≤ H →
      Real.log (max |(x : ℝ)| 1) ≤ c * Real.log (max H 2)

def w615107 (c : ℝ) : Prop :=
  0 < c ∧ ∀ A B : ℤ, w160820 A B ≠ 0 → w102580 A B →
    ∀ P : w131508 A B, ¬ IsOfFinAddOrder P → c * w444119 A B ≤ w633609 P

def w084473 (N : ℕ) : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ s : Finset (w131508 A B),
    (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N

def w428677 (C₀ : ℝ) : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ P : w131508 A B,
    |w633609 P - P.naiveHeight| ≤ C₀ * w444119 A B

def w613713 (C₀ : ℕ) : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → w102580 A B →
    ∀ G : AddSubgroup (w131508 A B), G.FG → ∀ s : Finset (w131508 A B),
      (∀ P ∈ s, P ∈ G ∧ w896388 P) → s.card ≤ C₀ ^ (1 + Module.finrank ℤ G)

def w670415 (c : ℝ) : Prop :=
  0 < c ∧ ∀ A B : ℤ, w160820 A B ≠ 0 → w102580 A B →
    ∀ P : w131508 A B, ¬ IsOfFinAddOrder P →
      c * Real.log |(w160820 A B : ℝ)| ≤ w633609 P

def w018761 (N : ℕ) : Prop :=
  ∀ A B : ℤ, w160820 A B ≠ 0 → ∀ P : w131508 A B, IsOfFinAddOrder P → addOrderOf P ≤ N

def w003614 (c : ℝ) : Prop :=
  0 < c ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → w588313 W →
    ∀ P : (W.baseChange ℚ).toAffine.Point, ¬ IsOfFinAddOrder P →
      c * Real.log |(W.Δ : ℝ)| ≤ w746151 P

def w240736 : ℕ := 15

def w004530 : ℕ := 8

def w768326 : ℕ := 26 + 3 * w240736

def w910806 (K : ℕ) : ℕ := 7 * K + 160

def w609154 : ℕ := 41 + 160 * w768326

def w118900 : ℕ := 4 ^ w609154 * (4 ^ w609154 - 1) / 2

def w837201 : ℕ :=
  ∑ i ∈ Finset.range (4 ^ (w609154 + 1)), ((i + 1) * (58).factorial) ^ 2

def w735774 : ℕ := 2 * (4 ^ (w609154 + 1) - 1) * w837201

def w891171 (K : ℕ) : ℕ := 2 * w118900 * w910806 K

def w072140 (H : ℕ) : ℕ := 7 * 9 ^ H

def w070932 (K : ℕ) : ℕ :=
  (w072140 (1 + w004530 * w891171 K) + 1) ^ 2 * (w891171 K + 1)

def w531394 (K : ℕ) : ℕ := max w735774 (w070932 K)

noncomputable def w685127 (K : ℕ) : ℝ := 1 / (w531394 K : ℝ)

noncomputable def w024755 (K : ℕ) : ℝ := w685127 K / 6

noncomputable def w437196 (K : ℕ) : ℝ := w685127 K / 78

def w698008 : ℕ := 160 * w768326 + 2

def w703920 (K : ℕ) : ℕ := 20 * 4 ^ (w698008 - 1) * w910806 K

def w492698 (K : ℕ) : ℕ :=
  max ((58).factorial * (2 * 4 ^ w698008))
    (w072140 (w004530 * w703920 K))

def w239225 (K : ℕ) : ℕ :=
  2 * ((w492698 K + 1) * (w492698 K + 1) * (2 * 4 ^ w492698 K)) + 1

def w971499 (K c : ℕ) : ℕ :=
  max (4 * (c + w004530) * w531394 K + 1) (w239225 K ^ 2)

def w403854 : Prop :=
  ∀ K : ℕ, w168928 (1 / 50) K → w615107 (w685127 K)

def w555887 : Prop :=
  ∀ K : ℕ, w168928 (1 / 50) K → w670415 (w024755 K)

def w395510 : Prop :=
  ∀ K : ℕ, w168928 (1 / 50) K → w018761 (w492698 K)

def w023990 : Prop :=
  ∀ K : ℕ, w168928 (1 / 50) K → w084473 (w239225 K)

def w412750 : Prop :=
  ∀ K c : ℕ, w168928 (1 / 50) K → w157527 c →
    w613713 (w971499 K c)

def w915849 : Prop :=
  ∀ K : ℕ, w168928 (1 / 50) K → w003614 (w437196 K)

def w720196 : Prop := w428677 w004530

def w864497 : Prop :=
  Computable w531394 ∧ Computable w492698 ∧ Computable w239225 ∧
    Computable₂ w971499

end w387988
