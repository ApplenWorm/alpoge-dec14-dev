import P.M90018

set_option autoImplicit false
noncomputable section

namespace w872523.P.w328365
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma w099627 {R : Type} [Ring R] (a b : Matrix ι ι ℤ) : v930430 R (a * b) = v930430 R a * v930430 R b := by
  ext i k; simp [v930430, mul_apply]

lemma w856003 {R : Type} [Ring R] : v930430 R (1 : Matrix ι ι ℤ) = 1 := by
  ext i k; by_cases h : i = k <;> simp [v930430, one_apply, h]

lemma w154257 (a : Matrix ι ι ℤ) (x : ι → ℝ) :
    (v930430 ℂ a *ᵥ fun i => (x i : ℂ)) = fun i => ((v930430 ℝ a *ᵥ x) i : ℂ) := by
  ext i; simp [mulVec, dotProduct, v930430]

lemma w701328 (a : Matrix ι ι ℤ) (m : ι → ℤ) :
    (v930430 ℂ a *ᵥ fun i => (m i : ℂ)) = fun i => ((a *ᵥ m) i : ℂ) := by
  ext i; simp [mulVec, dotProduct, v930430]

lemma v146168 (a : Matrix ι ι ℤ) (b : Matrix ι ι ℝ) :
    (v930430 ℝ a * b).map Complex.ofReal = v930430 ℂ a * b.map Complex.ofReal := by
  ext i k; simp [v930430, mul_apply]

lemma w111018 (b : Matrix ι ι ℝ) (a : Matrix ι ι ℤ) :
    (b * v930430 ℝ a).map Complex.ofReal = b.map Complex.ofReal * v930430 ℂ a := by
  ext i k; simp [v930430, mul_apply]

lemma v754893 (γ : GL ι ℤ) : Function.Bijective fun x : ι → ℝ => v930430 ℝ γ.1 *ᵥ x := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun x => v930430 ℝ (γ⁻¹).1 *ᵥ x, fun x => ?_, fun x => ?_⟩
  · simp only [mulVec_mulVec, ← w099627, Units.inv_mul, w856003, one_mulVec]
  · simp only [mulVec_mulVec, ← w099627, Units.mul_inv, w856003, one_mulVec]

end w872523.P.w328365

open w872523.P.w328365 Matrix in
theorem w872523.P.v072991 : w872523.w228005 := by
  intro ι _ _ g Λ P j j₁ γ hB hc
  unfold w872523.v359387 at hB ⊢
  obtain ⟨hb, hl, hj⟩ := hB
  refine ⟨?_, fun z => ?_, ?_⟩
  · have e : (fun x : ι → ℝ => (P * w872523.v930430 ℂ γ.1) *ᵥ fun i => (x i : ℂ)) =
        (fun x : ι → ℝ => P *ᵥ fun i => (x i : ℂ)) ∘ (fun x => w872523.v930430 ℝ γ.1 *ᵥ x) := by
      funext x; simp only [Function.comp, ← mulVec_mulVec, w154257]
    rw [e]; exact hb.comp (v754893 γ)
  · rw [hl z]; constructor
    · rintro ⟨m, rfl⟩
      refine ⟨(γ⁻¹).1 *ᵥ m, ?_⟩
      rw [← mulVec_mulVec, w701328, mulVec_mulVec, Units.mul_inv, one_mulVec]
    · rintro ⟨m, rfl⟩
      exact ⟨γ.1 *ᵥ m, by rw [← mulVec_mulVec, w701328]⟩
  · rw [Matrix.mul_assoc, ← v146168, hc, w111018, ← Matrix.mul_assoc, hj, Matrix.smul_mul]
