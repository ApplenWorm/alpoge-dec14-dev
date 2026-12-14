import P.M00384
set_option autoImplicit false
noncomputable section
namespace w810138.w527224.w557516
open Complex Filter Topology Metric
open w810138.w468798 (v017302)

open Polynomial IntermediateField in
theorem v709014 : w973852 := by
  intro f n H hf hn hH
  have ha : (1 : ℝ) ≤ |(f.leadingCoeff : ℝ)| := by exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.2 hf)
  have w119855 : 1 ≤ H := ha.trans (hH _)
  have hb : ∀ α : ℂ, aeval α f = 0 → ‖α‖ ≤ 1 + H := by
    intro α hα
    have hi : Function.Injective (algebraMap ℤ ℂ) := Int.cast_injective
    have hp : f.map (algebraMap ℤ ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff hi).2 hf
    have h1 := IsRoot.norm_lt_cauchyBound hp (a := α) (by rwa [IsRoot, eval_map, ← aeval_def])
    have h2 : (f.map (algebraMap ℤ ℂ)).cauchyBound ≤ H.toNNReal + 1 := by
      rw [cauchyBound]
      refine add_le_add (le_trans (div_le_self zero_le ?_) (Finset.sup_le fun i _ => ?_)) le_rfl
      · rw [leadingCoeff_map_of_injective hi, ← NNReal.coe_le_coe]
        simpa [Int.norm_eq_abs] using ha
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith), coeff_map]
        simpa [Int.norm_eq_abs] using hH i
    have h3 := NNReal.coe_le_coe.2 (h1.le.trans h2)
    rw [NNReal.coe_add, Real.coe_toNNReal _ (by linarith), NNReal.coe_one, coe_nnnorm] at h3
    linarith
  refine fun α hα => ⟨hb α hα, fun β hβ w713276 => ?_⟩
  have hq : f.map (algebraMap ℤ ℚ) ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).2 hf
  have hfin : ∀ x : ℂ, aeval x f = 0 → IsIntegral ℚ x ∧ Module.finrank ℚ ℚ⟮x⟯ ≤ n := by
    intro x hx
    have h1 : aeval x (f.map (algebraMap ℤ ℚ)) = 0 := by rwa [aeval_map_algebraMap]
    have h2 : IsIntegral ℚ x := IsAlgebraic.isIntegral ⟨_, hq, h1⟩
    refine ⟨h2, ?_⟩
    rw [adjoin.finrank h2]
    exact (natDegree_le_of_dvd (minpoly.dvd ℚ x h1) hq).trans (natDegree_map_le.trans hn)
  have w674330 := adjoin.finiteDimensional (hfin α hα).1
  have w399631 := adjoin.finiteDimensional (hfin β hβ).1
  have hK : Module.finrank ℚ ↥(ℚ⟮α⟯ ⊔ ℚ⟮β⟯) ≤ n ^ 2 :=
    (finrank_sup_le _ _).trans (by rw [sq]; exact Nat.mul_le_mul (hfin α hα).2 (hfin β hβ).2)
  have w514551 : FiniteDimensional ℚ ↥(ℚ⟮α⟯ ⊔ ℚ⟮β⟯) := inferInstance
  have m1 : α ∈ ℚ⟮α⟯ ⊔ ℚ⟮β⟯ := (le_sup_left : ℚ⟮α⟯ ≤ _) (mem_adjoin_simple_self ℚ α)
  have w066881 : β ∈ ℚ⟮α⟯ ⊔ ℚ⟮β⟯ := (le_sup_right : ℚ⟮β⟯ ≤ _) (mem_adjoin_simple_self ℚ β)
  generalize ℚ⟮α⟯ ⊔ ℚ⟮β⟯ = K at hK w514551 m1 w066881
  have hφ : ∀ (φ : K →ₐ[ℚ] ℂ) (x : K), aeval (φ x) f = φ (aeval x f) :=
    fun φ x => aeval_algHom_apply (φ : K →+* ℂ).toIntAlgHom x f
  have r1 : aeval (⟨α, m1⟩ : K) f = 0 := K.val.injective (by
    change K.val _ = K.val _
    rw [← hφ, map_zero]; exact hα)
  have r2 : aeval (⟨β, w066881⟩ : K) f = 0 := K.val.injective (by
    change K.val _ = K.val _
    rw [← hφ, map_zero]; exact hβ)
  set x : K := f.leadingCoeff • (⟨α, m1⟩ : K) - f.leadingCoeff • (⟨β, w066881⟩ : K) with hx
  have hxi : IsIntegral ℤ x := (isIntegral_leadingCoeff_smul f _ r1).sub (isIntegral_leadingCoeff_smul f _ r2)
  have w573381 : ∀ φ : K →ₐ[ℚ] ℂ, ‖φ x‖ = |(f.leadingCoeff : ℝ)| * ‖φ ⟨α, m1⟩ - φ ⟨β, w066881⟩‖ := fun φ => by
    rw [hx, ← smul_sub, map_zsmul, map_sub, zsmul_eq_mul, norm_mul, Complex.norm_intCast]
  have hx0 : x ≠ 0 := fun h => by
    have h1 := w573381 K.val
    rw [h, map_zero, norm_zero] at h1
    have h2 : 0 < ‖α - β‖ := norm_pos_iff.2 (sub_ne_zero.2 w713276)
    have h3 : (0 : ℝ) = |(f.leadingCoeff : ℝ)| * ‖α - β‖ := h1
    nlinarith
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_norm ℚ hxi)
  have hy0 : y ≠ 0 := fun h => by
    rw [h, map_zero] at hy
    exact hx0 (Algebra.norm_eq_zero_iff.1 hy.symm)
  classical
  have h1 := congrArg (fun z : ℂ => ‖z‖) (Algebra.norm_eq_prod_embeddings ℚ ℂ x)
  simp only [← hy, norm_prod] at h1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ K.val)] at h1
  have h2 : (1 : ℝ) ≤ ‖algebraMap ℚ ℂ (algebraMap ℤ ℚ y)‖ := by
    have : (1 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast Int.one_le_abs hy0
    simpa using this
  have h3 : ∏ φ ∈ Finset.univ.erase K.val, ‖φ x‖ ≤ ((4 * H) ^ 2) ^ (Finset.univ.erase K.val).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun φ _ => ?_
    have a1 := hb _ (by rw [hφ φ, r1, map_zero])
    have a2 := hb _ (by rw [hφ φ, r2, map_zero])
    have a3 := mul_le_mul (hH f.natDegree) ((norm_sub_le _ _).trans (add_le_add a1 a2)) (norm_nonneg _)
      (by linarith)
    rw [w573381]
    exact a3.trans (by nlinarith)
  have h4 : (Finset.univ.erase K.val).card + 1 ≤ n ^ 2 := by
    rw [Finset.card_erase_add_one (Finset.mem_univ _), Finset.card_univ, AlgHom.card]
    exact hK
  have h5 : ‖K.val x‖ ≤ ‖α - β‖ * (4 * H) ^ 2 := by
    rw [w573381, mul_comm]
    exact mul_le_mul_of_nonneg_left ((hH f.natDegree).trans (by nlinarith)) (norm_nonneg _)
  refine h2.trans (h1.le.trans ((mul_le_mul h5 h3 (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (by positivity)).trans ?_))
  rw [mul_assoc, ← pow_succ', pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by nlinarith) h4) (norm_nonneg _)

end w810138.w527224.w557516
