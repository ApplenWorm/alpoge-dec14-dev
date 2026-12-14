import P.M31033

section

noncomputable section
namespace w439130.v274497
open Polynomial w439130.One w439130.v262029.w988133.v625783

section Defs
variable {L : Type} [Field L] [CharZero L]

def w055631 (w : AbsoluteValue L ℝ) (N : ℝ) (ρ : L) (n : ℕ)
    (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ v446644 n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = N ^ (-e) ∧
      w (w285178 s - ρ * e) < 1

def w723127 (w : AbsoluteValue L ℝ) (q : ℕ) (N : ℝ) (ρ : L) (n : ℕ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → w899317 w n g →
      w055631 w N ρ n g →
    ∀ x, g.eval x = 0 → x ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = N ^ (-(e : ℝ)) ∧
      w (w285178 x - ρ * e) < 1
end Defs

def w317294 : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (q m : ℕ), q.Prime →
    IsNonarchimedean w →
  w (q : L) < 1 → ¬ q ∣ m → w (m : L) = 1

def w683398 : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (q m : ℕ) (N : ℝ)
    (c : ℕ → L) (e : ℕ → ℚ)
  (y : L), q.Prime → m < q → IsNonarchimedean w → 1 < N → y ≠ 0 → c m ≠ 0 →
  ∑ k ∈ Finset.range (m + 1), c k * y ^ k = 0 →
  (∀ k ≤ m, c k ≠ 0 → ¬ q ∣ (e k).den ∧ w (c k) = N ^ (-(e k : ℝ))) →
  ∃ f : ℚ, ¬ q ∣ f.den ∧ w y = N ^ (-(f : ℝ))

def w568621 : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ) (q m : ℕ)
    (N : ℝ) (ρ j : L)
  (z w399938 : ℕ → L) (e : ℕ → ℚ) (f : ℚ), q.Prime → IsNonarchimedean w → w (q : L) < 1 → 1 < N →
      w ρ ≤ 1 →
  ¬ q ∣ f.den → ∑ i ∈ Finset.range (m + 1), z i = 0 → ∑ i ∈ Finset.range (m + 1),
      (i : L) * z i ≠ 0 →
  (∀ k ≤ m, w (z k) ≤ w (∑ i ∈ Finset.range (m + 1), (i : L) * z i)) →
  (∀ k ≤ m, z k ≠ 0 → ¬ q ∣ (e k).den ∧ w (z k) = N ^ (-((e k + k * f : ℚ) : ℝ)) ∧
    w (w399938 k - ρ * (e k : L)) < 1) →
  (∑ i ∈ Finset.range (m + 1), (i : L) * z i) * j + ∑ i ∈ Finset.range (m + 1), z i * w399938 i = 0 →
  w (j - ρ * (f : L)) < 1

def w085233 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
    (q n : ℕ)
  (N : ℝ) (ρ : L), q.Prime → n + 1 < q → IsNonarchimedean w → w (q : L) < 1 → 1 < N → w ρ ≤ 1 →
    w723127 w q N ρ n → w723127 w q N ρ (n + 1)

def w986796 : Prop := w317294 → w569701 → w086557 → w477578 → w957166 →
    w935396 →
  w683398 → w568621 → w085233

end w439130.v274497
