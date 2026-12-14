import Mathlib
import P.M28223
import P.M38332
import P.M83831

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w598703

open NumberField IsDedekindDomain

noncomputable section

open Classical in
def w162727 (K : Type) [Field K] [NumberField K] {ι : Type} (x : ι → K) : ℝ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K),
    if ∃ i j : ι, v.valuation K (x i) ≠ v.valuation K (x j) then (Ideal.absNorm v.asIdeal : ℝ) else 1

def w201619 (K : Type) [Field K] [NumberField K] {ι : Type} (x : ι → K) : ℝ :=
  Real.log (w162727 K x) / (Module.finrank ℚ K : ℝ)

def w120204 (A : ℝ) (B : ℕ) (K₀ K : Type) [Field K₀] [NumberField K₀] [Field K] [NumberField K]
    {ι : Type} (x : ι → K) : ℝ :=
  A * (w201619 K x + w733392.w280798 K) + A * (Module.finrank ℚ K : ℝ) ^ B * (1 + w733392.w280798 K₀)

def w012384 : Prop :=
  ∀ m μ : ℕ, ∃ (A : ℝ) (B : ℕ), ∀ (K₀ K : Type) [Field K₀] [NumberField K₀] [Field K] [NumberField K]
    [Algebra K₀ K], Module.finrank K₀ K ≤ μ → ∀ x : Fin (m + 1) → K, (∀ i, x i ≠ 0) →
      ∑ i, x i = 0 → ∃ i j : Fin (m + 1), i ≠ j ∧ w733392.v818239 (x i / x j) ≤ w120204 A B K₀ K x

def w424946 : Prop :=
  ∀ m : ℕ, ∃ (A : ℝ) (B : ℕ), ∀ (K : Type) [Field K] [NumberField K] (x : Fin (m + 1) → K),
    (∀ i, x i ≠ 0) → ∑ i, x i = 0 → ∃ i j : Fin (m + 1), i ≠ j ∧
      w733392.v818239 (x i / x j) ≤ A * (w201619 K x + w733392.w280798 K + (Module.finrank ℚ K : ℝ) ^ B)

def w022801 : Prop :=
  ∀ m μ : ℕ, ∃ (A : ℝ) (B : ℕ), ∀ (K₀ K : Type) [Field K₀] [NumberField K₀] [Field K] [NumberField K]
    [Algebra K₀ K], Module.finrank K₀ K ≤ μ → ∀ x : Fin (m + 1) → K, ∑ i, x i = 0 →
      (∀ S : Finset (Fin (m + 1)), S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, x i ≠ 0) →
        ∀ i j : Fin (m + 1), w733392.v818239 (x i / x j) ≤ w120204 A B K₀ K x

def w471585 : Prop := w022801 → w012384

def w240827 : Prop := w424946 → w012384

def v454453 {F : Type} [Field F] {n : ℕ} (a : Fin n → ℤ) (x : Fin n → F) : F := ∏ i, x i ^ a i

def v261831 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  q.IsPrime ∧ ∀ i : Fin n, MvPolynomial.X i ∉ q

def w978905 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {x | x ∈ w099071.w687955 q ∧ ∀ i, x i ≠ 0}

def w437001 {n : ℕ} (Y : Set (Fin n → ℂ)) : ℕ :=
  Module.finrank ℤ (Submodule.span ℤ {a : Fin n → ℤ | ∀ x ∈ Y, v454453 a x = 1})

def w316019 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℤ :=
  (n : ℤ) - (w437001 (w978905 q) : ℤ) - (w211692.w455328 q : ℤ)

def w894341 : Prop :=
  w012384 → ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), v261831 p →
    ∃ S : Finset (Fin n → ℤ), (∀ a ∈ S, a ≠ 0) ∧
      ∀ (Λ : Submodule ℤ (Fin n → ℤ)) (q : Ideal (MvPolynomial (Fin n) ℂ)), v261831 q → p ≤ q →
        (∀ a ∈ Λ, ∀ x ∈ w978905 q, v454453 a x = 1) →
        w211692.w455328 p < w211692.w455328 q + Module.finrank ℤ Λ →
          ∃ a ∈ S, ∀ x ∈ w978905 q, v454453 a x = 1

def w413159 : Prop :=
  w012384 → ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), v261831 p → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
      (∀ q ∈ Qs, v261831 q ∧ p ≤ q ∧ w316019 q < e) ∧
        ∀ q : Ideal (MvPolynomial (Fin n) ℂ), v261831 q → p ≤ q → w316019 q < e → ∃ q' ∈ Qs, q' ≤ q

def w797695 : Prop :=
  w012384 → ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), v261831 p →
    {q : Ideal (MvPolynomial (Fin n) ℂ) | v261831 q ∧ p ≤ q ∧
      ∀ q' : Ideal (MvPolynomial (Fin n) ℂ), v261831 q' → p ≤ q' → q' < q →
        w316019 q < w316019 q'}.Finite

theorem w593789 (n : ℕ) : v261831 (⊥ : Ideal (MvPolynomial (Fin n) ℂ)) :=
  ⟨Ideal.isPrime_bot, fun i h => MvPolynomial.X_ne_zero i (Ideal.mem_bot.1 h)⟩

theorem w157984 {F : Type} [Field F] {n : ℕ} (a b : Fin n → ℤ) (x : Fin n → F) (hx : ∀ i, x i ≠ 0) :
    v454453 (a + b) x = v454453 a x * v454453 b x := by
  unfold v454453
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hx i) _ _

theorem w329364 {F : Type} [Field F] {n : ℕ} (x : Fin n → F) : v454453 0 x = 1 := by
  simp [v454453]

end

end w598703
