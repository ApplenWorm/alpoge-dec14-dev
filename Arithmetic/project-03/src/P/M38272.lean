import P.M65570
import P.M62944

namespace w439130.w611278.w949397

open Complex Matrix w242173.K w595962

variable {g : ℕ}

theorem w854314 (τ : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g))
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    w443008 τ (a + (2 : ℝ) • w502884 l) = w443008 τ a + (2 : ℂ) • w439130.w611278.w778996 τ l.1 l.2 := by
  funext i
  simp only [w443008, w040329, w502884, w439130.w611278.w778996, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  push_cast
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  ring_nf

theorem w756777 : w891226 := by
  intro g τ z z' hτ w031074
  have h : w421579 τ := hτ
  obtain ⟨a, rfl⟩ := w839084 h z
  obtain ⟨a', rfl⟩ := w839084 h z'
  obtain ⟨κ, hκ, e⟩ := w031074
  have w755921 (b : V (Fin g)) : v821038 2 τ ((2 : ℝ)⁻¹ • b) = v779970 2 τ b := funext fun t => by
    rw [w791820 h, w242173.K.v821038, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
  have key : v821038 2 τ ((2 : ℝ)⁻¹ • a') = (ex (w040329 a'.1 ⬝ᵥ w443008 τ a') * κ *
      (ex (w040329 a.1 ⬝ᵥ w443008 τ a))⁻¹) • v821038 2 τ ((2 : ℝ)⁻¹ • a) := by
    rw [w755921, w755921]
    funext c
    have e' := congrFun e c
    simp only [w439130.w611278.w352600, Pi.smul_apply, smul_eq_mul] at e' ⊢
    rw [w668848 h, w668848 h, e', sub_eq_add_neg, sub_eq_add_neg, w340837, w340837]
    field_simp [w384488]
  obtain ⟨l, hl⟩ := h.v803332 key
  refine ⟨l.1, l.2, ?_⟩
  have ha' : a' = a + (2 : ℝ) • w502884 l := by
    have := congrArg (fun v : V (Fin g) => (2 : ℝ) • v) hl
    simpa only [smul_add, smul_inv_smul₀ (two_ne_zero' ℝ)] using this
  rw [ha', w854314]

end w439130.w611278.w949397
