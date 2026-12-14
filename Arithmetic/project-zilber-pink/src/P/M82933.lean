import P.M80413

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w209888.w417231
open w581521.H
open Module (finrank)

theorem w060706 (w109143 : w810138.F.w781405) {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k] {a : ℂ} (m : a ∈ k) (i : IsIntegral ℤ a) (a0 : a ≠ 0)
    {B : ℝ} (b : ∀ σ : ℂ ≃+* ℂ, ‖σ a‖ ≤ B) : B ≤ ‖a‖ * B ^ finrank ℚ k := by
  classical
  have w858269 : 0 ≤ B := (norm_nonneg _).trans (b (.refl ℂ))
  have cn : Countable k := (Module.finBasis ℚ k).equivFun.injective.countable
  have w399631 : IsIntegral ℤ (⟨a, m⟩ : k) := (isIntegral_algHom_iff (algebraMap k ℂ).toIntAlgHom (algebraMap k ℂ).injective).1 i
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_norm ℚ w399631)
  have z0 : z ≠ 0 := fun e => a0 (congrArg Subtype.val (Algebra.norm_eq_zero_iff.1 (hz.symm.trans (by rw [e, map_zero]))))
  have e := congrArg norm (Algebra.norm_eq_prod_embeddings ℚ ℂ (⟨a, m⟩ : k))
  rw [← hz, eq_intCast, map_intCast, Complex.norm_intCast, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k.val)] at e
  have p := Finset.prod_le_prod₀ (s := Finset.univ.erase k.val) (g := fun _ => B) (fun (σ : k →ₐ[ℚ] ℂ) _ => norm_nonneg (σ ⟨a, m⟩)) fun σ _ => by
    obtain ⟨τ, h⟩ := (w109143 k.toSubfield cn).1 σ.toRingHom
    exact (congrArg norm (h ⟨a, m⟩)).symm.trans_le (b τ)
  rw [Finset.prod_const] at p
  rw [← AlgHom.card ℚ k ℂ, ← Finset.card_univ, ← Finset.card_erase_add_one (Finset.mem_univ k.val), pow_succ, ← mul_assoc]
  refine le_mul_of_one_le_left w858269 (le_trans ?_ (e.trans_le (mul_le_mul_of_nonneg_left p (norm_nonneg _))))
  exact_mod_cast Int.one_le_abs z0

theorem depth (w109143 : w810138.F.w781405) {D : w063846} {C : D.v410370} {k : IntermediateField ℚ ℂ} {y : w295602 D.n ℝ} {η : ℝ} (h : C.w231743 k y)
    (o : C.v489348 k y η) : Real.exp (-(C.r 3 * (finrank ℚ k * η))) ≤ w987572 D (C.θ 3) (C.𝒯 3) y := by
  obtain ⟨w512593, s, s0, hs⟩ := o
  have := h.2.1
  have B := (C.base 3 three_pos dvd_rfl).1.model
  obtain ⟨T, T1, w074002⟩ := B.w344779 y h.1
  refine le_trans ?_ (Finset.single_le_sum (f := fun T => ∏ i ∈ T, ‖C.θ 3 y i‖ / ‖C.θ 3 y‖) (fun _ _ => by positivity) T1)
  have p := Finset.prod_le_prod₀ (s := T) (f := fun _ => Real.exp (-(finrank ℚ k * η))) (g := fun i => ‖C.θ 3 y i‖ / ‖C.θ 3 y‖)
    (fun _ _ => (Real.exp_pos _).le) fun i hi => by
      have l := w060706 w109143 (hs i).1 (hs i).2.1 (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 w074002 i hi)) (hs i).2.2
      have u : ‖s • C.θ 3 y‖ ≤ Real.exp η := (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun j => (hs j).2.2 (.refl ℂ)
      rw [norm_smul] at u
      rw [norm_mul, ← Real.exp_nat_mul, mul_assoc] at l
      rw [le_div_iff₀ (norm_pos_iff.2 (B.ne y h.1)), Real.exp_neg, inv_mul_le_iff₀' (Real.exp_pos _)]
      exact le_of_mul_le_mul_left (u.trans l) (norm_pos_iff.2 s0)
  rw [Finset.prod_const, ← Real.exp_nat_mul, mul_neg] at p
  refine (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity)))).trans p
  exact T.card_le_univ.trans_eq (Fintype.card_fin _)

end w581521.w209888.w417231
