module
public import P.M93498

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130
namespace w333883
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w847237 (p : ℕ) {ν : Type} {dep : ν → ℕ} (τ : ν → ℝ) (δ : ℝ) (a : v174850 dep) :
    v957260 p (fun l => τ l + δ) a = v957260 p τ a + δ * v957260 p 1 a := by
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [nsmul_eq_mul, Pi.one_apply]
  ring

end w333883

open w357961.w560388.w846893 in
theorem w308857 : w066906 := by
  intro p _ K _ ν n k τ δ γ hδ Q hQ
  rw [Submodule.mem_inf] at hQ
  obtain ⟨h1, h2⟩ := hQ
  rw [w606670] at h1 h2 ⊢
  intro a ha
  have e1 : v957260 p 1 a ≤ (k : ℝ) := h1 a ha
  have e2 : v957260 p τ a ≤ γ := h2 a ha
  rw [w333883.w847237]
  nlinarith [mul_le_mul_of_nonneg_left e1 hδ]

end w439130
