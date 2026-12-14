module

public import P.M61491
public import P.M31838
public import Mathlib.NumberTheory.NumberField.House

public section

namespace w387988.w623502

open NumberField Module Polynomial w351061

variable {K : Type} [Field K] [NumberField K]

private lemma w462484 (hK : finrank ℚ K = 2) {y : K} (hy : IsIntegral ℤ y)
    {B : ℝ} (hB : house y ≤ B) :
    ∃ a b : ℤ, |(a : ℝ)| ≤ 2 * B ∧ |(b : ℝ)| ≤ B ^ 2 ∧ y ^ 2 - a * y + b = 0 := by
  classical
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) hy)
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_norm ℚ hy)
  have hcard : Nat.card (K →ₐ[ℚ] ℂ) = 2 := by rw [← Fintype.card_eq_nat_card, AlgHom.card, hK]
  obtain ⟨σ, τ, hστ, huniv⟩ := Nat.card_eq_two_iff.1 hcard
  have hu : (Finset.univ : Finset (K →ₐ[ℚ] ℂ)) = {σ, τ} := by
    rw [← Finset.coe_inj, Finset.coe_univ, Finset.coe_pair, huniv]
  have w592256 := trace_eq_sum_embeddings (K := ℚ) (E := ℂ) (x := y)
  have hnm := Algebra.norm_eq_prod_embeddings ℚ ℂ y
  rw [hu, Finset.sum_pair hστ, ← ha, eq_intCast, eq_ratCast, Rat.cast_intCast] at w592256
  rw [hu, Finset.prod_pair hστ, ← hb, eq_intCast, eq_ratCast, Rat.cast_intCast] at hnm
  have hσ : ‖σ y‖ ≤ B := (norm_embedding_le_house y σ.toRingHom).trans hB
  have hτ : ‖τ y‖ ≤ B := (norm_embedding_le_house y τ.toRingHom).trans hB
  refine ⟨a, b, ?_, ?_, ?_⟩
  · rw [← Complex.norm_intCast, w592256]
    linarith [norm_add_le (σ y) (τ y)]
  · rw [← Complex.norm_intCast, hnm, norm_mul, sq]
    exact mul_le_mul hσ hτ (norm_nonneg _) ((norm_nonneg _).trans hσ)
  · apply (σ : K →+* ℂ).injective
    simp only [AlgHom.coe_toRingHom, map_add, map_sub, map_mul, map_pow, map_intCast, w592256, hnm,
      map_zero]
    ring

private lemma w562007 (hK : finrank ℚ K = 2) {j : ℕ} {z : K} (hz : ht z ≤ j) :
    Height.mulHeight₁ z ≤ 9 ^ j := by
  rw [w048554, hK]
  calc Real.exp (((2 : ℕ) : ℝ) * ht z) ≤ Real.exp ((2 * j : ℕ) : ℝ) := by
        gcongr; push_cast; linarith
    _ = (Real.exp 1 ^ 2) ^ j := by rw [← pow_mul, Real.exp_one_pow]
    _ ≤ 9 ^ j := by
        gcongr
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]

private noncomputable def w336486 [DecidableEq K] (t : ℕ × ℤ × ℤ) : Finset K :=
  ((X ^ 2 - C (t.2.1 : K) * X + C (t.2.2 : K)).roots.toFinset).image (· / (t.1 : K))

omit [NumberField K] in
private lemma w562778 [DecidableEq K] (t : ℕ × ℤ × ℤ) :
    (w336486 t : Finset K).card ≤ 2 :=
  Finset.card_image_le.trans <| (Multiset.toFinset_card_le _).trans <|
    (card_roots' (X ^ 2 - C (t.2.1 : K) * X + C (t.2.2 : K))).trans <| by compute_degree

private def v000441 (Y : ℕ) : Finset (ℕ × ℤ × ℤ) :=
  Finset.Icc 1 Y ×ˢ Finset.Icc (-(2 * Y ^ 2 : ℤ)) (2 * Y ^ 2) ×ˢ Finset.Icc (-(Y ^ 4 : ℤ)) (Y ^ 4)

private lemma w283697 {Y : ℕ} (hY : 1 ≤ Y) : (v000441 Y).card * 2 ≤ 30 * Y ^ 7 := by
  have e2 : (2 * (Y : ℤ) ^ 2 + 1 - -(2 * (Y : ℤ) ^ 2)).toNat = 4 * Y ^ 2 + 1 := by
    rw [show 2 * (Y : ℤ) ^ 2 + 1 - -(2 * (Y : ℤ) ^ 2) = ((4 * Y ^ 2 + 1 : ℕ) : ℤ) by
      push_cast; ring, Int.toNat_natCast]
  have w033666 : ((Y : ℤ) ^ 4 + 1 - -(Y : ℤ) ^ 4).toNat = 2 * Y ^ 4 + 1 := by
    rw [show (Y : ℤ) ^ 4 + 1 - -(Y : ℤ) ^ 4 = ((2 * Y ^ 4 + 1 : ℕ) : ℤ) by
      push_cast; ring, Int.toNat_natCast]
  rw [v000441, Finset.card_product, Finset.card_product, Nat.card_Icc, Int.card_Icc,
    Int.card_Icc, e2, w033666, Nat.add_sub_cancel]
  have h2 : 4 * Y ^ 2 + 1 ≤ 5 * Y ^ 2 := by have := Nat.one_le_pow 2 Y hY; omega
  have h4 : 2 * Y ^ 4 + 1 ≤ 3 * Y ^ 4 := by have := Nat.one_le_pow 4 Y hY; omega
  calc Y * ((4 * Y ^ 2 + 1) * (2 * Y ^ 4 + 1)) * 2 ≤ Y * ((5 * Y ^ 2) * (3 * Y ^ 4)) * 2 := by
        gcongr
    _ = 30 * Y ^ 7 := by ring

private lemma w812374 [DecidableEq K] (hden : w601318) (hK : finrank ℚ K = 2)
    {j : ℕ} {z : K} (hz : ht z ≤ j) : ∃ t ∈ v000441 (9 ^ j), z ∈ w336486 t := by
  set Y : ℕ := 9 ^ j with w850221
  obtain ⟨w115161, D, hD, hint, w348618⟩ := hden K z
  have hY : Height.mulHeight₁ z ≤ Y := by
    rw [w850221]; push_cast; exact w562007 hK hz
  have w060523 : D ≤ Y := by exact_mod_cast w348618.trans hY
  have hy : house ((D : K) * z) ≤ (Y : ℝ) ^ 2 := by
    rw [house_nat_mul, sq]
    exact mul_le_mul (by exact_mod_cast w060523) (w115161.trans hY) (house_nonneg z) (by positivity)
  obtain ⟨a, b, ha, hb, hab⟩ := w462484 hK hint hy
  rw [← pow_mul] at hb
  have ha' : |a| ≤ 2 * (Y : ℤ) ^ 2 := by exact_mod_cast ha
  have hb' : |b| ≤ (Y : ℤ) ^ 4 := by exact_mod_cast hb
  refine ⟨(D, a, b), ?_, ?_⟩
  · simp only [v000441, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨hD, w060523⟩, abs_le.1 ha', abs_le.1 hb'⟩
  · refine Finset.mem_image.2 ⟨D * z, ?_, by
      have : (D : K) ≠ 0 := by exact_mod_cast hD.ne'
      field_simp⟩
    rw [Multiset.mem_toFinset, mem_roots (Monic.ne_zero (by monicity!))]
    simpa using hab

theorem w819251 : w422013 := by
  intro hden j K _ _ hK
  classical
  have hsub : {z : K | ht z ≤ j} ⊆
      ↑((v000441 (9 ^ j)).biUnion (w336486 (K := K))) :=
    fun z hz ↦ by
      obtain ⟨t, htc, hzt⟩ := w812374 hden hK hz
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨t, htc, hzt⟩)
  have hcard : ((v000441 (9 ^ j)).biUnion (w336486 (K := K))).card ≤ w532846 j := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ 2 fun t _ ↦
      w562778 t).trans ?_)
    rw [smul_eq_mul, w532846, mul_comm 7 j, pow_mul]
    exact w283697 (Nat.one_le_pow _ _ (by norm_num))
  exact (Set.encard_le_encard hsub).trans <| by
    rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hcard

end w387988.w623502
