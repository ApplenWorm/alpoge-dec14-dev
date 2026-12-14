module
public import Mathlib

@[expose] public section

noncomputable section

namespace w439130.w250134

open NumberField Module InfinitePlace mixedEmbedding NNReal
open scoped IntermediateField ENNReal

private theorem w495980 (F : Type) [Field F] [NumberField F] :
    minkowskiBound F ↑1 <
      ((NNReal.sqrt (discr F).natAbs * 2 ^ finrank ℚ F + 1 : ℝ≥0) : ℝ≥0∞) := by
  have hK : |discr F| ≤ ((discr F).natAbs : ℤ) := (Int.natCast_natAbs _).ge
  refine lt_of_le_of_lt ?_ (ENNReal.coe_lt_coe.mpr (lt_add_one _))
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one,
    ENNReal.ofReal_one, one_mul, mixedEmbedding.finrank, volume_fundamentalDomain_latticeBasis,
    ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat,
    show ((NNReal.sqrt (discr F).natAbs : ℝ≥0) : ℝ≥0∞) =
      (1 : ℝ≥0∞) * NNReal.sqrt (discr F).natAbs by
      rw [one_mul]]
  gcongr
  · exact pow_le_one₀ (by positivity) (by simp)
  · rwa [← NNReal.coe_le_coe, coe_nnnorm, Int.norm_eq_abs, ← Int.cast_abs,
      NNReal.coe_natCast, ← Int.cast_natCast, Int.cast_le]

private theorem w242985 (F : Type) [Field F] [NumberField F] :
    ∃ θ : 𝓞 F, ℚ⟮(θ : F)⟯ = ⊤ ∧ ∀ w : InfinitePlace F,
      w θ ≤ Real.sqrt (discr F).natAbs * 2 ^ finrank ℚ F + 2 := by
  set B : ℝ≥0 := NNReal.sqrt (discr F).natAbs * 2 ^ finrank ℚ F + 1 with hB
  have w816854 : (B : ℝ) = Real.sqrt (discr F).natAbs * 2 ^ finrank ℚ F + 1 := by simp [hB]
  have h0 : 0 ≤ Real.sqrt (discr F).natAbs * 2 ^ finrank ℚ F := by positivity
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  rcases w₀.isReal_or_isComplex with h | h
  · obtain ⟨θ, hθ, hw⟩ := exists_primitive_element_lt_of_isReal F h (B := B)
      ((w495980 F).trans_le (le_mul_of_one_le_left zero_le
        (mod_cast one_le_convexBodyLTFactor F)))
    refine ⟨θ, hθ, fun w => (hw w).le.trans ?_⟩
    rw [NNReal.coe_max, NNReal.coe_one]
    exact max_le (by linarith) (by linarith)
  · obtain ⟨θ, hθ, hw⟩ := exists_primitive_element_lt_of_isComplex F h (B := B)
      ((w495980 F).trans_le (le_mul_of_one_le_left zero_le
        (mod_cast one_le_convexBodyLT'Factor F)))
    refine ⟨θ, hθ, fun w => (hw w).le.trans ?_⟩
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith

private theorem w277124 (F : Type) [Field F] [NumberField F] (θ : 𝓞 F)
    (hθ : ℚ⟮(θ : F)⟯ = ⊤) (M : ℝ) (hM : 1 ≤ M) (w753458 : ∀ w : InfinitePlace F, w θ ≤ M)
    (c : F) :
    ∃ b : 𝓞 F, ∀ w : InfinitePlace F, w (c - b) ≤ finrank ℚ F * M ^ finrank ℚ F := by
  classical
  let pb := PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral (R := ℚ) (θ : F)) hθ
  have hgen : pb.gen = θ := PowerBasis.ofAdjoinSimpleEqTop_gen _ _
  set r := pb.basis.repr c
  refine ⟨∑ i, (⌊r i⌋ : 𝓞 F) * θ ^ (i : ℕ), fun w => ?_⟩
  have hc : c = ∑ i, (r i : F) * (θ : F) ^ (i : ℕ) := by
    conv_lhs => rw [← pb.basis.sum_repr c]
    simp [pb.coe_basis, hgen, Algebra.smul_def, r]
  have key : c - ((∑ i, (⌊r i⌋ : 𝓞 F) * θ ^ (i : ℕ) : 𝓞 F) : F) =
      ∑ i, ((Int.fract (r i) : ℚ) : F) * (θ : F) ^ (i : ℕ) := by
    rw [hc]
    simp only [RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul, map_pow, map_intCast]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.fract, Rat.cast_sub, Rat.cast_intCast, sub_mul]
  rw [key, ← norm_embedding_eq, map_sum]
  calc ‖∑ i, w.embedding (((Int.fract (r i) : ℚ) : F) * (θ : F) ^ (i : ℕ))‖
      ≤ ∑ i, ‖w.embedding (((Int.fract (r i) : ℚ) : F) * (θ : F) ^ (i : ℕ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i : Fin pb.dim, M ^ finrank ℚ F := by
        gcongr with i
        rw [map_mul, map_pow, norm_mul, norm_pow, map_ratCast, Complex.norm_ratCast,
          norm_embedding_eq, abs_of_nonneg (by exact_mod_cast Int.fract_nonneg _)]
        calc ((Int.fract (r i) : ℚ) : ℝ) * w θ ^ (i : ℕ) ≤ 1 * M ^ (i : ℕ) := by
              exact mul_le_mul (mod_cast (Int.fract_lt_one _).le)
                (pow_le_pow_left₀ (apply_nonneg w _) (w753458 w) _)
                (pow_nonneg (apply_nonneg w _) _) zero_le_one
          _ ≤ M ^ finrank ℚ F := by
              rw [one_mul, pb.finrank]
              exact pow_le_pow_right₀ hM i.2.le
    _ = finrank ℚ F * M ^ finrank ℚ F := by simp [pb.finrank]

theorem w561006 (d : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ c : F, ∃ b : 𝓞 F, ∀ v : InfinitePlace F, v (c - b) ≤ Real.exp (C * (1 + Real.log |(discr F : ℝ)|)) := by
  set A : ℝ := d * 2 ^ ((d + 2) * d)
  have hA : 0 ≤ A := by positivity
  refine ⟨A + d + 1, by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)], fun F _ _ hd c => ?_⟩
  obtain ⟨θ, hθ, w753458⟩ := w242985 F
  set N : ℝ := ((discr F).natAbs : ℝ)
  have hN : N = |(discr F : ℝ)| := by simp [N, Nat.cast_natAbs]
  have hN1 : 1 ≤ N := by
    simp only [N, Nat.one_le_cast]
    exact Int.natAbs_pos.mpr (discr_ne_zero F)
  set M : ℝ := Real.sqrt N * 2 ^ finrank ℚ F + 2
  have hM1 : 1 ≤ M := le_add_of_nonneg_of_le (by positivity) (by norm_num)
  have hMN : M ≤ 2 ^ (d + 2) * N := by
    have hs : Real.sqrt N ≤ N := Real.sqrt_le_left (by linarith) |>.mpr (by nlinarith)
    have h2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    simp only [M, hd, pow_add]
    nlinarith
  obtain ⟨b, hb⟩ := w277124 F θ hθ M hM1 w753458 c
  refine ⟨b, fun v => (hb v).trans ?_⟩
  rw [hd, ← hN, mul_add, mul_one, Real.exp_add, mul_comm (A + d + 1) (Real.log N),
    ← Real.rpow_def_of_pos (by linarith)]
  calc (d : ℝ) * M ^ d ≤ d * (2 ^ (d + 2) * N) ^ d := by gcongr
    _ = A * N ^ d := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ Real.exp (A + d + 1) * N ^ (A + d + 1) := by
        gcongr
        · linarith [Real.add_one_le_exp (A + d + 1), (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
        · rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

end w439130.w250134
