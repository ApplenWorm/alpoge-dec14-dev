import Mathlib
set_option autoImplicit false

namespace w341306.w074002
open NumberField Polynomial Module
variable {L : Type} [Field L]
theorem w926364 [NumberField L] {r : ℕ} (hr : finrank ℚ L ≤ r) {z : L} (hz : IsIntegral ℤ z) (z0 : z ≠ 0) {A : ℝ} (A1 : 1 ≤ A) (h : ∀ ι : L →+* ℂ, ‖ι z‖ ≤ A) :
    (∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ A ^ r ∧ IsIntegral ℤ ((m : L) * z⁻¹)) ∧ ∀ ι : L →+* ℂ, ‖ι z⁻¹‖ ≤ A ^ r := by
  classical
  let Z : 𝓞 L := ⟨z, hz⟩
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {Z}))
  rw [Ideal.absNorm_span_singleton] at hw
  have e : (((Algebra.norm ℤ Z).natAbs : ℕ) : ℝ) = ∏ σ : L →ₐ[ℚ] ℂ, ‖σ z‖ := by
    rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings ℚ ℂ z, show Algebra.norm ℚ z = (Algebra.norm ℤ Z : ℚ) from (Algebra.coe_norm_int Z).symm, map_intCast,
      Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
  have pr : ∀ s : Finset (L →ₐ[ℚ] ℂ), ∏ σ ∈ s, ‖σ z‖ ≤ A ^ r := fun s =>
    (Finset.prod_le_prod₀ (s := s) (f := fun σ => ‖σ z‖) (g := fun _ => A) (fun _ _ => norm_nonneg _) fun σ _ => h (σ : L →+* ℂ)).trans (by
      rw [Finset.prod_const]
      exact pow_le_pow_right₀ A1 (s.card_le_univ.trans ((AlgHom.card ℚ L ℂ).trans_le hr)))
  generalize (Algebra.norm ℤ Z).natAbs = m at hw e
  have m0 : 0 < m := Nat.cast_pos.1 (e ▸ Finset.prod_pos fun σ _ => norm_pos_iff.2 ((_root_.map_ne_zero σ).2 z0))
  refine ⟨⟨m, m0, e ▸ pr _, ?_⟩, fun ι => ?_⟩
  · have q : (w : L) * z = m := (congrArg (algebraMap (𝓞 L) L) hw).trans (map_natCast _ m)
    rw [← q, mul_inv_cancel_right₀ z0]
    exact w.isIntegral_coe
  · have p : 0 < ‖ι z‖ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 z0)
    rw [map_inv₀, norm_inv, inv_le_iff_one_le_mul₀' p]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ι.toRatAlgHom)] at e
    exact ((Nat.one_le_cast.2 m0).trans_eq e).trans (mul_le_mul_of_nonneg_left (pr _) p.le)
theorem lead {f : L[X]} {y : L} (h : ∀ i, IsIntegral ℤ (f.coeff i)) (e : f.IsRoot y) : IsIntegral ℤ (f.leadingCoeff * y) := by
  obtain ⟨g, rfl⟩ := (mem_lifts f).1 ((lifts_iff_coeff_lifts (f := algebraMap (integralClosure ℤ L) L) f).2 fun i => ⟨⟨_, h i⟩, rfl⟩)
  rw [leadingCoeff_map_of_injective Subtype.val_injective, ← Algebra.smul_def]
  exact isIntegral_trans _ (isIntegral_leadingCoeff_smul g y (by rwa [IsRoot, eval_map_algebraMap] at e))
theorem w257306 {f : ℂ[X]} {y : ℂ} {A B : ℝ} (w085608 : f ≠ 0) (e : f.IsRoot y) (w160042 : 0 ≤ A) (h : ∀ i < f.natDegree, ‖f.coeff i‖ ≤ A) (l : ‖f.leadingCoeff⁻¹‖ ≤ B) :
    ‖y‖ ≤ A * B + 1 := by
  have q : ‖y‖ ≤ (((Finset.range f.natDegree).sup fun i => ‖f.coeff i‖₊ : NNReal) : ℝ) / ‖f.leadingCoeff‖ + 1 := (e.norm_lt_cauchyBound w085608).le
  have s : ((Finset.range f.natDegree).sup fun i => ‖f.coeff i‖₊) ≤ (⟨A, w160042⟩ : NNReal) := Finset.sup_le fun i hi => h i (Finset.mem_range.1 hi)
  rw [div_eq_mul_inv, ← norm_inv] at q
  exact q.trans (add_le_add_left (mul_le_mul (NNReal.coe_le_coe.2 s) l (norm_nonneg _) w160042) 1)
end w341306.w074002
