module
public import Mathlib

@[expose] public section

noncomputable section
namespace w387988.w430892.w122540
open NumberField Module Polynomial

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

theorem w157371 (x : 𝓞 L) (hx : IntermediateField.adjoin F {(x : L)} = ⊤) :
    aeval x (derivative (minpoly ℤ x)) ∈ differentIdeal (𝓞 F) (𝓞 L) := by
  have hxF : IsIntegral (𝓞 F) x := Algebra.IsIntegral.isIntegral x
  have w859824 : IsIntegral ℤ x := Algebra.IsIntegral.isIntegral x
  have hdvd : minpoly (𝓞 F) x ∣ (minpoly ℤ x).map (algebraMap ℤ (𝓞 F)) :=
    minpoly.isIntegrallyClosed_dvd hxF (by rw [aeval_map_algebraMap, minpoly.aeval])
  obtain ⟨h, hh⟩ := hdvd
  have hadj : Algebra.adjoin F {algebraMap (𝓞 L) L x} = ⊤ :=
    Algebra.adjoin_eq_top_of_primitive_element (Algebra.IsAlgebraic.isAlgebraic _) hx
  have hmem := aeval_derivative_mem_differentIdeal (𝓞 F) F L x hadj
  have key : aeval x (derivative (minpoly ℤ x)) =
      aeval x (derivative (minpoly (𝓞 F) x)) * aeval x h := by
    rw [← aeval_map_algebraMap (𝓞 F), ← derivative_map, hh, derivative_mul, map_add, map_mul, map_mul,
      minpoly.aeval, zero_mul, add_zero]
  rw [key]
  exact Ideal.mul_mem_right _ _ hmem

theorem w896689 (x : 𝓞 L) : aeval x (derivative (minpoly ℤ x)) ≠ 0 := by
  have w859824 : IsIntegral ℤ x := Algebra.IsIntegral.isIntegral x
  have hxL : IsIntegral ℤ (x : L) := w859824.map (IsScalarTower.toAlgHom ℤ (𝓞 L) L)
  intro h0
  have w713276 := (Algebra.IsSeparable.isSeparable ℚ (x : L)).aeval_derivative_ne_zero (minpoly.aeval ℚ (x : L))
  apply w713276
  have hm : minpoly ℤ (x : L) = minpoly ℤ x :=
    minpoly.algebraMap_eq (FaithfulSMul.algebraMap_injective (𝓞 L) L) x
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hxL, derivative_map, aeval_map_algebraMap, hm]
  have := congrArg (algebraMap (𝓞 L) L) h0
  rwa [map_zero, ← aeval_algebraMap_apply] at this

theorem w384922 {x : L} (hxL : IsIntegral ℤ x) {B : ℝ} (hB : ∀ σ : L →ₐ[ℚ] ℂ, ‖σ x‖ ≤ B) :
    ∀ z ∈ ((minpoly ℤ x).map (algebraMap ℤ ℂ)).roots, ‖z‖ ≤ B := by
  intro z hz
  have w333658 : aeval z (minpoly ℤ x) = 0 := by
    rw [mem_roots', IsRoot.def, eval_map_algebraMap] at hz
    exact hz.2
  have w500641 : aeval z (minpoly ℚ x) = 0 := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hxL, aeval_map_algebraMap, w333658]
  obtain ⟨σ, hσ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
    (fun s => ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩) w500641
  rw [← hσ]
  exact hB σ

theorem w765757 {x : L} (hxL : IsIntegral ℤ x) {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ σ : L →ₐ[ℚ] ℂ, ‖σ x‖ ≤ B)
    (σ : L →ₐ[ℚ] ℂ) :
    ‖σ (aeval x (derivative (minpoly ℤ x)))‖ ≤
      (finrank ℚ L : ℝ) ^ 2 * 2 ^ finrank ℚ L * B ^ finrank ℚ L := by
  set P := minpoly ℤ x with hP
  set d := finrank ℚ L
  have w295639 : P.Monic := minpoly.monic hxL
  have hdP : P.natDegree ≤ d := by
    rw [hP, ← (minpoly.monic hxL).natDegree_map (algebraMap ℤ ℚ),
      ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hxL]
    exact minpoly.natDegree_le _
  have w385395 : 1 ≤ P.natDegree := (minpoly.natDegree_pos hxL).nat_succ_le
  have hroots := w384922 hxL hB
  set Q := P.map (algebraMap ℤ ℂ) with hQ
  have w308868 : Q.natDegree = P.natDegree := w295639.natDegree_map _
  have hcoeff : ∀ i, ‖Q.coeff i‖ ≤ B ^ (P.natDegree - i) * P.natDegree.choose i := fun i =>
    coeff_le_of_roots_le i w295639 (IsAlgClosed.splits _) hroots
  have hz : ‖σ x‖ ≤ B := hB σ
  have w107972 : σ (aeval x (derivative P)) = eval (σ x) (derivative Q) := by
    have h := (aeval_algHom_apply (σ.restrictScalars ℤ) x (derivative P)).symm
    rw [AlgHom.coe_restrictScalars'] at h
    rw [h, hQ, derivative_map, eval_map_algebraMap]
  rw [w107972]
  have hlt : (derivative Q).natDegree < P.natDegree := by
    rw [← w308868]; exact natDegree_derivative_lt (by omega)
  rw [eval_eq_sum_range' hlt]
  have w220495 : ∀ i ∈ Finset.range P.natDegree, ‖(derivative Q).coeff i * σ x ^ i‖ ≤
      (d : ℝ) * 2 ^ d * B ^ d := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [coeff_derivative, norm_mul, norm_mul, norm_pow]
    have h1 : ‖Q.coeff (i + 1)‖ ≤ B ^ (P.natDegree - (i + 1)) * 2 ^ P.natDegree := by
      refine (hcoeff (i + 1)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact_mod_cast Nat.choose_le_two_pow _ _
    have h2 : ‖((i : ℂ) + 1)‖ ≤ d := by
      have : ((i : ℂ) + 1) = ((i + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_natCast]
      exact_mod_cast (by omega : i + 1 ≤ d)
    have h3 : ‖σ x‖ ^ i ≤ B ^ i := pow_le_pow_left₀ (norm_nonneg _) hz i
    have h4 : B ^ (P.natDegree - (i + 1)) * B ^ i ≤ B ^ d := by
      rw [← pow_add]; exact pow_le_pow_right₀ hB1 (by omega)
    have h5 : (2 : ℝ) ^ P.natDegree ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hdP
    calc ‖Q.coeff (i + 1)‖ * ‖((i : ℂ) + 1)‖ * ‖σ x‖ ^ i
        ≤ (B ^ (P.natDegree - (i + 1)) * 2 ^ P.natDegree) * d * B ^ i := by
          gcongr
      _ = (d : ℝ) * 2 ^ P.natDegree * (B ^ (P.natDegree - (i + 1)) * B ^ i) := by ring
      _ ≤ (d : ℝ) * 2 ^ d * B ^ d := by gcongr
  calc ‖∑ i ∈ Finset.range P.natDegree, (derivative Q).coeff i * σ x ^ i‖
      ≤ ∑ i ∈ Finset.range P.natDegree, ‖(derivative Q).coeff i * σ x ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range P.natDegree, (d : ℝ) * 2 ^ d * B ^ d := Finset.sum_le_sum w220495
    _ = P.natDegree * ((d : ℝ) * 2 ^ d * B ^ d) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ d * ((d : ℝ) * 2 ^ d * B ^ d) := by gcongr
    _ = (d : ℝ) ^ 2 * 2 ^ d * B ^ d := by ring

theorem w662437 (x : 𝓞 L) (hx : IntermediateField.adjoin F {(x : L)} = ⊤) {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ σ : L →ₐ[ℚ] ℂ, ‖σ x‖ ≤ B) :
    ((discr L).natAbs : ℝ) ≤ ((finrank ℚ L : ℝ) ^ 2 * 2 ^ finrank ℚ L * B ^ finrank ℚ L) ^ finrank ℚ L *
      (discr F).natAbs ^ finrank F L := by
  set y := aeval x (derivative (minpoly ℤ x)) with hy
  have hxL : IsIntegral ℤ (x : L) := RingOfIntegers.isIntegral_coe x
  have hyL : (y : L) = aeval (x : L) (derivative (minpoly ℤ (x : L))) := by
    rw [minpoly.algebraMap_eq (FaithfulSMul.algebraMap_injective (𝓞 L) L) x]
    exact (aeval_algebraMap_apply L x _).symm
  have hy0 : y ≠ 0 := w896689 x
  have hD : Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) ≤ (Algebra.norm ℤ y).natAbs := by
    have h1 := Ideal.absNorm_dvd_absNorm_of_le
      ((Ideal.span_singleton_le_iff_mem _).2 (w157371 (F := F) x hx))
    rw [Ideal.absNorm_span_singleton] at h1
    exact Nat.le_of_dvd (Int.natAbs_pos.2 (Algebra.norm_ne_zero_iff.2 hy0)) h1
  have hN : ((Algebra.norm ℤ y).natAbs : ℝ) ≤
      ((finrank ℚ L : ℝ) ^ 2 * 2 ^ finrank ℚ L * B ^ finrank ℚ L) ^ finrank ℚ L := by
    have e : ((Algebra.norm ℤ y).natAbs : ℝ) = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (y : L))‖ := by
      rw [← Algebra.coe_norm_int]
      simp [Complex.norm_intCast]
    rw [e, Algebra.norm_eq_prod_embeddings ℚ ℂ, norm_prod]
    calc ∏ σ : L →ₐ[ℚ] ℂ, ‖σ y‖
        ≤ ∏ _σ : L →ₐ[ℚ] ℂ, ((finrank ℚ L : ℝ) ^ 2 * 2 ^ finrank ℚ L * B ^ finrank ℚ L) := by
          gcongr with σ _
          rw [hyL]
          exact w765757 hxL hB1 hB σ
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, AlgHom.card]
  have w435385 := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)
  rw [w435385]
  push_cast
  gcongr
  exact (Nat.cast_le.2 hD).trans hN

end w387988.w430892.w122540
