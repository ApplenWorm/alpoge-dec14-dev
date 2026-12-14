import P.M26794

noncomputable section

namespace w439130.w893729.v010040

open Module NumberField w848704
open scoped Classical

namespace w527944

open NumberField.mixedEmbedding IntermediateField
open scoped ENNReal NNReal

theorem w495980 (F : Type) [Field F] [NumberField F] (d : ℕ)
    (hd : finrank ℚ F ≤ d) :
    minkowskiBound F ↑1 < (NNReal.sqrt ((discr F).natAbs : ℝ≥0) * 2 ^ d + 1 : ℝ≥0) := by
  have : NNReal.sqrt ((discr F).natAbs : ℝ≥0) * 2 ^ d + 1 - 1 <
      NNReal.sqrt ((discr F).natAbs : ℝ≥0) * 2 ^ d + 1 := by
    simp only [add_tsub_cancel_right, lt_add_iff_pos_right, zero_lt_one]
  refine lt_of_le_of_lt ?_ (ENNReal.coe_lt_coe.mpr this)
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    add_tsub_cancel_right, Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one,
    ENNReal.ofReal_one, one_mul, mixedEmbedding.finrank, volume_fundamentalDomain_latticeBasis,
    ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat,
    show (NNReal.sqrt ((discr F).natAbs : ℝ≥0) : ℝ≥0∞) =
      (1 : ℝ≥0∞) * NNReal.sqrt ((discr F).natAbs : ℝ≥0) by rw [one_mul]]
  gcongr
  · exact pow_le_one₀ (by positivity) (by simp)
  · rw [← NNReal.coe_le_coe, coe_nnnorm, Int.norm_eq_abs, NNReal.coe_natCast, Nat.cast_natAbs,
      Int.cast_abs]
  all_goals first | exact hd | exact one_le_two

theorem w211147 (F : Type) [Field F] [NumberField F] (d : ℕ) (hd : finrank ℚ F ≤ d) :
    ∃ a : 𝓞 F, ℚ⟮(a : F)⟯ = ⊤ ∧
      ∀ w : InfinitePlace F, w (a : F) ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ d + 2 := by
  set B : ℝ≥0 := NNReal.sqrt ((discr F).natAbs : ℝ≥0) * 2 ^ d + 1 with w332491
  have w816854 : (B : ℝ) = Real.sqrt |(discr F : ℝ)| * 2 ^ d + 1 := by
    rw [w332491, NNReal.coe_add, NNReal.coe_mul, Real.coe_sqrt, NNReal.coe_pow,
      NNReal.coe_natCast, Nat.cast_natAbs, Int.cast_abs]
    simp
  have hB1 : (1 : ℝ) ≤ B := by
    rw [w816854]
    have : 0 ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ d := by positivity
    linarith
  have hM := w495980 F d hd
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  by_cases hw : w₀.IsReal
  · have hB : minkowskiBound F ↑1 < convexBodyLTFactor F * B := by
      refine lt_of_lt_of_le hM ?_
      calc ((B : ℝ≥0) : ℝ≥0∞) = 1 * B := by rw [one_mul]
        _ ≤ convexBodyLTFactor F * B := by gcongr; exact mod_cast one_le_convexBodyLTFactor F
    obtain ⟨a, ha, hb⟩ := exists_primitive_element_lt_of_isReal F hw hB
    refine ⟨a, ha, fun w => ?_⟩
    have := (hb w).le
    rw [NNReal.coe_max, NNReal.coe_one, max_eq_left hB1, w816854] at this
    linarith
  · have hw' : w₀.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    have hB : minkowskiBound F ↑1 < convexBodyLT'Factor F * B := by
      refine lt_of_lt_of_le hM ?_
      calc ((B : ℝ≥0) : ℝ≥0∞) = 1 * B := by rw [one_mul]
        _ ≤ convexBodyLT'Factor F * B := by gcongr; exact mod_cast one_le_convexBodyLT'Factor F
    obtain ⟨a, ha, hb⟩ := exists_primitive_element_lt_of_isComplex F hw' hB
    refine ⟨a, ha, fun w => ?_⟩
    have h1 := (hb w).le
    have h2 : Real.sqrt (1 + (B : ℝ) ^ 2) ≤ 1 + B := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have h3 := h1.trans h2
    rw [w816854] at h3
    linarith

theorem w014367 (F : Type) [Field F] [NumberField F] (d : ℕ) :
    Real.sqrt |(discr F : ℝ)| * 2 ^ d + 2 ≤ Real.exp ((d + 2) * (v341924 F + 1)) := by
  have hD1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have w760782 : 0 ≤ v341924 F := Real.log_nonneg hD1
  have hs1 : 1 ≤ Real.sqrt |(discr F : ℝ)| := Real.one_le_sqrt.mpr hD1
  have hs : Real.sqrt |(discr F : ℝ)| ≤ |(discr F : ℝ)| := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hp : (2 : ℝ) ^ (d + 2) ≤ Real.exp (d + 2) := by
    calc (2 : ℝ) ^ (d + 2) ≤ Real.exp 1 ^ (d + 2) := by gcongr
      _ = Real.exp (d + 2) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have w354342 : |(discr F : ℝ)| = Real.exp (v341924 F) := by
    rw [v341924, Real.exp_log (by linarith)]
  calc Real.sqrt |(discr F : ℝ)| * 2 ^ d + 2
      ≤ 2 ^ (d + 2) * |(discr F : ℝ)| := by
        have h4 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
        rw [pow_add]; nlinarith
    _ ≤ Real.exp (d + 2) * Real.exp (v341924 F) := by rw [w354342]; gcongr
    _ = Real.exp ((d + 2) + v341924 F) := by rw [← Real.exp_add]
    _ ≤ Real.exp ((d + 2) * (v341924 F + 1)) := by
        gcongr
        nlinarith

end w527944

theorem w527944 : w159997 := by
  intro d
  refine ⟨((d : ℝ) + 2) ^ 2, ?_⟩
  intro F _ _ hd
  obtain ⟨a, ha, hb⟩ := w527944.w211147 F d hd
  have hint : IsIntegral ℚ (a : F) := (a.isIntegral_coe).tower_top
  have hadj : Algebra.adjoin ℚ {(a : F)} = ⊤ :=
    (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic hint.isAlgebraic).mp ha
  let pb := PowerBasis.ofAdjoinEqTop hint hadj
  refine ⟨pb.basis.reindex (finCongr pb.finrank.symm), fun i => ?_⟩
  have w200934 : pb.basis.reindex (finCongr pb.finrank.symm) i = (a : F) ^ (i : ℕ) := by
    rw [Basis.reindex_apply, PowerBasis.coe_basis]
    simp [pb]
    rfl
  rw [w200934]
  refine ⟨a.isIntegral_coe.pow _, fun v => ?_⟩
  have hD1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have w760782 : 0 ≤ v341924 F := Real.log_nonneg hD1
  have w537358 : (1 : ℝ) ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ d + 2 := by
    have := Real.sqrt_nonneg |(discr F : ℝ)|; have : (0 : ℝ) ≤ 2 ^ d := by positivity
    nlinarith
  have hi : (i : ℕ) ≤ d := (i.isLt.le.trans hd)
  rw [map_pow]
  calc v (a : F) ^ (i : ℕ) ≤ (Real.sqrt |(discr F : ℝ)| * 2 ^ d + 2) ^ (i : ℕ) := by
        gcongr; exact hb v
    _ ≤ (Real.sqrt |(discr F : ℝ)| * 2 ^ d + 2) ^ d := pow_le_pow_right₀ w537358 hi
    _ ≤ Real.exp ((d + 2) * (v341924 F + 1)) ^ d :=
        pow_le_pow_left₀ (by positivity) (w527944.w014367 F d) d
    _ = Real.exp (d * ((d + 2) * (v341924 F + 1))) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (((d : ℝ) + 2) ^ 2 * (v341924 F + 1)) := by
        refine Real.exp_le_exp.mpr ?_
        have h0 : (0 : ℝ) ≤ d := by positivity
        have h1 : (0 : ℝ) ≤ v341924 F + 1 := by linarith
        nlinarith [mul_nonneg (mul_nonneg h0 h0) h1, mul_nonneg h0 h1]

end w439130.w893729.v010040
