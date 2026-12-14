import P.M85888

noncomputable section
namespace w439130.F
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace MeasureTheory Module w439130.v896959

theorem w694273 : w093795 := by
  intro F _ _ I hI t ht hN
  have w110546 : 1 ≤ finrank ℚ F := Module.finrank_pos
  set D : ℝ := |((discr F : ℤ) : ℝ)| with w134855
  have hD1 : 1 ≤ D := by
    have h0 : (discr F : ℤ) ≠ 0 := discr_ne_zero F
    rw [w134855, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
  have hc : Real.exp (w627752 F) = Real.exp 1 * D := by
    unfold w627752; rw [Real.exp_add, Real.exp_log (by linarith)]
  have hc0 : 0 < Real.exp (w627752 F) := Real.exp_pos _
  have w128625 : (0:ℝ) < Ideal.absNorm I := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => hI (Ideal.absNorm_eq_zero_iff.1 h))
  have hP0 : 0 ≤ ∏ w : InfinitePlace F, t w ^ w.mult :=
    Finset.prod_nonneg fun w _ => pow_nonneg (ht w).le _
  have w728137 : ∏ w : InfinitePlace F, (Real.exp (w627752 F) * t w) ^ w.mult =
      Real.exp (w627752 F) ^ finrank ℚ F * ∏ w : InfinitePlace F, t w ^ w.mult := by
    rw [Finset.prod_congr rfl (fun w _ => mul_pow (Real.exp (w627752 F)) (t w) w.mult),
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_mult_eq]
  have w036682 : (Ideal.absNorm I : ℝ) * Real.sqrt D * 2 ^ finrank ℚ F <
      ((2:ℝ) ^ nrRealPlaces F * Real.pi ^ nrComplexPlaces F) *
        ∏ w : InfinitePlace F, (Real.exp (w627752 F) * t w) ^ w.mult := by
    have w296089 : D ≤ D ^ finrank ℚ F := le_self_pow₀ hD1 (by omega)
    have w085506 : 1 ≤ D ^ finrank ℚ F := one_le_pow₀ hD1
    have hsq : Real.sqrt D ≤ D ^ finrank ℚ F := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have w032940 : (2:ℝ) ^ finrank ℚ F < Real.exp 1 ^ finrank ℚ F :=
      pow_lt_pow_left₀ (by have := Real.exp_one_gt_d9; linarith) (by norm_num) (by omega)
    have hcd : Real.sqrt D * 2 ^ finrank ℚ F < Real.exp (w627752 F) ^ finrank ℚ F := by
      rw [hc, mul_pow]
      calc Real.sqrt D * 2 ^ finrank ℚ F ≤ D ^ finrank ℚ F * 2 ^ finrank ℚ F :=
            mul_le_mul_of_nonneg_right hsq (by positivity)
        _ < D ^ finrank ℚ F * Real.exp 1 ^ finrank ℚ F := mul_lt_mul_of_pos_left w032940 (by positivity)
        _ = Real.exp 1 ^ finrank ℚ F * D ^ finrank ℚ F := mul_comm _ _
    have hfac : 1 ≤ (2:ℝ) ^ nrRealPlaces F * Real.pi ^ nrComplexPlaces F :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (one_le_pow₀ (by linarith [Real.pi_gt_three]))
    calc (Ideal.absNorm I : ℝ) * Real.sqrt D * 2 ^ finrank ℚ F
          = (Ideal.absNorm I : ℝ) * (Real.sqrt D * 2 ^ finrank ℚ F) := by ring
      _ < (Ideal.absNorm I : ℝ) * Real.exp (w627752 F) ^ finrank ℚ F := mul_lt_mul_of_pos_left hcd w128625
      _ ≤ Real.exp (w627752 F) ^ finrank ℚ F * ∏ w : InfinitePlace F, t w ^ w.mult := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left hN (by positivity)
      _ ≤ ((2:ℝ) ^ nrRealPlaces F * Real.pi ^ nrComplexPlaces F) *
            (Real.exp (w627752 F) ^ finrank ℚ F * ∏ w : InfinitePlace F, t w ^ w.mult) :=
            le_mul_of_one_le_left (mul_nonneg (by positivity) hP0) hfac
      _ = _ := by rw [w728137]
  let f : InfinitePlace F → NNReal := fun w => ⟨Real.exp (w627752 F) * t w, (mul_pos hc0 (ht w)).le⟩
  have hNN : ((Ideal.absNorm I : NNReal) * NNReal.sqrt ‖discr F‖₊ * 2 ^ finrank ℚ F) <
      convexBodyLTFactor F * ∏ w, f w ^ w.mult := by
    rw [← NNReal.coe_lt_coe]
    have e1 : (((Ideal.absNorm I : NNReal) * NNReal.sqrt ‖discr F‖₊ * 2 ^ finrank ℚ F : NNReal) : ℝ) =
        (Ideal.absNorm I : ℝ) * Real.sqrt D * 2 ^ finrank ℚ F := by
      simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast, Real.coe_sqrt, coe_nnnorm,
        Int.norm_eq_abs, NNReal.coe_ofNat, w134855]
    have e2 : ((convexBodyLTFactor F * ∏ w, f w ^ w.mult : NNReal) : ℝ) =
        ((2:ℝ) ^ nrRealPlaces F * Real.pi ^ nrComplexPlaces F) *
          ∏ w : InfinitePlace F, (Real.exp (w627752 F) * t w) ^ w.mult := by
      simp only [convexBodyLTFactor, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat,
        NNReal.coe_real_pi, NNReal.coe_prod]
      congr 1
    rw [e1, e2]; exact w036682
  have hI' : I ∈ nonZeroDivisors (Ideal (𝓞 F)) := mem_nonZeroDivisors_of_ne_zero hI
  have w380577 : ((FractionalIdeal.mk0 F ⟨I, hI'⟩ : (FractionalIdeal (nonZeroDivisors (𝓞 F)) F)ˣ) :
      FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) := by
    simp
  obtain ⟨a, ha, ha0, hlt⟩ := exists_ne_zero_mem_ideal_lt F (f := f) (FractionalIdeal.mk0 F ⟨I, hI'⟩) (by
    rw [convexBodyLT_volume, minkowskiBound.eq_1, volume_fundamentalDomain_fractionalIdealLatticeBasis,
      volume_fundamentalDomain_latticeBasis, mixedEmbedding.finrank, w380577, FractionalIdeal.coeIdeal_absNorm]
    simp only [Rat.cast_natCast, ENNReal.ofReal_natCast]
    calc (Ideal.absNorm I : ENNReal) * (2⁻¹ ^ nrComplexPlaces F * ((NNReal.sqrt ‖discr F‖₊ : NNReal) : ENNReal)) *
          2 ^ finrank ℚ F
        ≤ (Ideal.absNorm I : ENNReal) * (1 * ((NNReal.sqrt ‖discr F‖₊ : NNReal) : ENNReal)) * 2 ^ finrank ℚ F := by
          gcongr; exact pow_le_one₀ (by simp) (ENNReal.inv_le_one.2 one_le_two)
      _ < _ := by rw [one_mul]; exact_mod_cast hNN)
  rw [w380577] at ha
  obtain ⟨u, w560246, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 ha
  refine ⟨u, w560246, ?_, fun w => ?_⟩
  · rintro rfl; exact ha0 (by simp)
  · exact (hlt w).le

end w439130.F
