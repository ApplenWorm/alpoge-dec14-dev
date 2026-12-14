import P.M79214

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

variable {n : ℕ}

def v455516 (Δ : MvPolynomial (Fin n) ℂ) (ξ : v506607 n) : ℝ :=
  ‖MvPolynomial.eval ξ Δ‖ / (1 + w142498 ξ) ^ (Δ.totalDegree + 1)

section Polynomial
variable (Δ : MvPolynomial (Fin n) ℂ) (ξ : v506607 n)

theorem w622393 : 0 ≤ v455516 Δ ξ :=
  div_nonneg (norm_nonneg _) (pow_pos (w754003 ξ) _).le

theorem w206379 : 0 < v455516 Δ ξ ↔ MvPolynomial.eval ξ Δ ≠ 0 := by
  rw [v455516, div_pos_iff_of_pos_right (pow_pos (w754003 ξ) _), norm_pos_iff]

theorem w342226 : v455516 Δ ξ ≤ ‖MvPolynomial.eval ξ Δ‖ :=
  div_le_self (norm_nonneg _) (one_le_pow₀ (w140862 ξ))

theorem w099098 : ‖MvPolynomial.eval ξ Δ‖ = v455516 Δ ξ * (1 + w142498 ξ) ^ (Δ.totalDegree + 1) :=
  (div_mul_cancel₀ _ (pow_pos (w754003 ξ) _).ne').symm

theorem w932602 (a : ℕ) (t C : ℝ) : v455516 Δ ξ ^ a * t ≤ C ↔
    ‖MvPolynomial.eval ξ Δ‖ ^ a * t ≤ C * (1 + w142498 ξ) ^ (a * (Δ.totalDegree + 1)) := by
  rw [v455516, div_pow, div_mul_eq_mul_div, ← pow_mul', div_le_iff₀ (pow_pos (w754003 ξ) _)]

theorem w160078 : ∃ K ≥ (1 : ℝ), ∀ ξ, v455516 Δ ξ * (1 + w142498 ξ) ≤ K := by
  obtain ⟨C, -, hC⟩ := w111741 Δ
  refine ⟨max C 1, le_max_right _ _, fun ξ => le_trans ?_ (le_max_left _ _)⟩
  have h := hC ξ
  rw [w099098, pow_succ', ← mul_assoc] at h
  exact le_of_mul_le_mul_right h (pow_pos (w754003 ξ) _)

theorem w748965 : ∃ K ≥ (1 : ℝ), ∀ ξ, v455516 Δ ξ ≤ K := by
  obtain ⟨K, hK, h⟩ := w160078 Δ
  exact ⟨K, hK, fun ξ => (le_mul_of_one_le_right (w622393 Δ ξ) (w140862 ξ)).trans (h ξ)⟩

theorem w571811 {a b : ℕ} (hab : a ≤ b) : ∃ K ≥ (1 : ℝ), ∀ ξ, v455516 Δ ξ ^ b ≤ K * v455516 Δ ξ ^ a := by
  obtain ⟨K, hK, h⟩ := w748965 Δ
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hab
  refine ⟨K ^ c, one_le_pow₀ hK, fun ξ => ?_⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (w622393 Δ ξ) (h ξ) c) (pow_nonneg (w622393 Δ ξ) a)

end Polynomial

variable {X : Type} {U : w166840 X n}

theorem w361669 {x : X} (hx : MvPolynomial.eval (U.p x) U.Δ ≠ 0) : -Real.log (v455516 U.Δ (U.p x)) =
    (U.Δ.totalDegree + 1) * U.α x - Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖ := by
  rw [v455516, Real.log_div (norm_ne_zero_iff.2 hx) (pow_pos (w754003 _) _).ne', Real.log_pow, w166840.α]
  push_cast
  ring

variable [TopologicalSpace X]

theorem w323616 {f : X → ℂ} (hf : U.w750543 f) {a : ℕ} {C : ℝ}
    (h : ∀ x ∈ U.Ω, v455516 U.Δ (U.p x) ^ a * ‖f x‖ ≤ C) : U.w418478 f :=
  ⟨hf, a, C, fun x hx => (w932602 _ _ _ _ _).1 (h x hx)⟩

theorem w229665 {ι : Type*} [Finite ι] {F : ι → X → ℂ} (h : ∀ i, U.w418478 (F i)) :
    ∃ a : ℕ, ∃ C > (0 : ℝ), ∀ i, ∀ x ∈ U.Ω, v455516 U.Δ (U.p x) ^ a * ‖F i x‖ ≤ C := by
  obtain ⟨a, C, hC, hb⟩ := w628308 h
  exact ⟨a, C, hC, fun i x hx => (w932602 _ _ _ _ _).2 (hb i x hx)⟩

theorem w712994 (fl : w458000) (hU : U.w169128) {r : ℕ} {W : Fin r → X → ℂ}
    (hW : ∀ i, U.w418478 (W i)) (h : ∀ x ∈ U.Ω, 0 < v728589 W x) :
    ∃ a : ℕ, ∃ C > (0 : ℝ), ∀ x ∈ U.Ω, v455516 U.Δ (U.p x) ^ a ≤ C * v728589 W x := by
  obtain ⟨a, C, hC⟩ := fl n X U r W hU hW h
  refine ⟨a, max C 1, lt_max_of_lt_right one_pos, fun x hx => ?_⟩
  have h₁ : v455516 U.Δ (U.p x) ^ a * 1 ≤ C * v728589 W x := by
    rw [w932602, mul_one, mul_right_comm]
    exact hC x hx
  rw [mul_one] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h x hx).le)

end w439130.w705092.v776857
