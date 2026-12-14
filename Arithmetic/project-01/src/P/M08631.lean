import Mathlib
set_option autoImplicit false

noncomputable section
namespace w675311.w812874
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Module MeasureTheory
open scoped nonZeroDivisors NNReal ENNReal IntermediateField
variable (K : Type) [Field K] [NumberField K]

theorem v560712 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)

theorem w352937 (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {B F : ℝ≥0} (hF : 1 ≤ F)
    (h : (FractionalIdeal.absNorm I.1 : ℝ) * |(discr K : ℝ)| * 2 ^ finrank ℚ K < B) : minkowskiBound K I < F * B := by
  have n0 : (0 : ℝ) ≤ (FractionalIdeal.absNorm I.1 : ℝ) := Rat.cast_nonneg.2 (FractionalIdeal.absNorm_nonneg _)
  have d := v560712 K
  have a : minkowskiBound K I ≤ ENNReal.ofReal ((FractionalIdeal.absNorm I.1 : ℝ) * |(discr K : ℝ)| * 2 ^ finrank ℚ K) := by
    rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis, volume_fundamentalDomain_latticeBasis, mixedEmbedding.finrank,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul n0, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    refine mul_le_mul_left (mul_le_mul_right ((mul_le_of_le_one_left' (pow_le_one₀ (by positivity) (by simp))).trans ?_) _) _
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
    exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  refine a.trans_lt (lt_of_lt_of_le ?_ (le_mul_of_one_le_left' (by exact_mod_cast hF)))
  rw [← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 h

theorem small (I : Ideal (𝓞 K)) {D : ℕ} (w109557 : 0 < D) (hI : (D : 𝓞 K) ∈ I) : ∃ (x : 𝓞 K) (t : ℕ), x ∈ I ∧ 0 < t ∧ (t : ℝ) ≤ (4 * |(discr K : ℝ)|) ^ finrank ℚ K ∧
    (∀ ι : K →+* ℂ, ‖ι x‖ ≤ 4 * |(discr K : ℝ)| * D) ∧ ∀ y ∈ I, x ∣ t * y := by
  have d := v560712 K
  have w575353 : finrank ℚ K ≠ 0 := finrank_pos.ne'
  have w269440 := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hI)
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at w269440
  have n0 : (0 : ℝ) < Ideal.absNorm I := by exact_mod_cast Nat.pos_of_dvd_of_pos w269440 (Nat.pow_pos w109557)
  have w648101 : I ≠ 0 := by
    rintro rfl
    simp at n0
  obtain ⟨ν, w095620, e⟩ : ∃ ν : ℝ, 0 ≤ ν ∧ ν ^ finrank ℚ K = Ideal.absNorm I := ⟨_, by positivity, Real.rpow_inv_natCast_pow n0.le w575353⟩
  have w682954 : ν ≤ D := le_of_pow_le_pow_left₀ w575353 (by positivity) (by rw [e]; exact_mod_cast Nat.le_of_dvd (Nat.pow_pos w109557) w269440)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ≥0, (ρ : ℝ) = 4 * |(discr K : ℝ)| * ν := ⟨⟨_, by positivity⟩, rfl⟩
  obtain ⟨a, ⟨x, hx, rfl⟩, a0, ha⟩ := exists_ne_zero_mem_ideal_lt K (f := fun _ => ρ) (FractionalIdeal.mk0 K ⟨I, mem_nonZeroDivisors_of_ne_zero w648101⟩) (by
    rw [convexBodyLT_volume, Finset.prod_pow_eq_pow_sum, sum_mult_eq]
    have := w352937 K (FractionalIdeal.mk0 K ⟨I, mem_nonZeroDivisors_of_ne_zero w648101⟩) (B := ρ ^ finrank ℚ K) (one_le_convexBodyLTFactor K) (by
      rw [FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, NNReal.coe_pow, hρ, mul_pow, mul_pow, e, Rat.cast_natCast]
      have p1 : (2 : ℝ) ^ finrank ℚ K < 4 ^ finrank ℚ K := pow_lt_pow_left₀ (by norm_num) (by norm_num) w575353
      have p2 := le_self_pow₀ d w575353
      have w042049 := mul_lt_mul p1 p2 (by linarith) (by positivity)
      have w182631 := mul_lt_mul_of_pos_right w042049 n0
      linarith)
    exact_mod_cast this)
  have hx' : x ∈ I := hx
  obtain ⟨J, w683407⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hx')
  have w733626 : ((Ideal.absNorm I : ℝ) * Ideal.absNorm J) = ∏ w : InfinitePlace K, w (x : K) ^ mult w := by
    rw [prod_eq_abs_norm, ← Nat.cast_mul, ← map_mul, ← w683407, Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int, Nat.cast_natAbs]
    push_cast
    rfl
  have up : ∏ w : InfinitePlace K, w (x : K) ^ mult w ≤ (ρ : ℝ) ^ finrank ℚ K := by
    rw [← sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg _ _) _) fun w _ => pow_le_pow_left₀ (apply_nonneg _ _) (ha w).le _
  refine ⟨x, Ideal.absNorm J, hx', Nat.pos_of_ne_zero fun z => a0 ?_, ?_, fun ι => (ha (mk ι)).le.trans ?_, fun y hy => ?_⟩
  · rw [Ideal.absNorm_eq_zero_iff.1 z, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at w683407
    simp [w683407]
  · rw [← w733626, hρ, mul_pow, e, mul_comm] at up
    exact le_of_mul_le_mul_right up n0
  · rw [hρ]
    exact mul_le_mul_of_nonneg_left w682954 (by positivity)
  · rw [← Ideal.mem_span_singleton, w683407, mul_comm I]
    exact Ideal.mul_mem_mul (Ideal.absNorm_mem J) hy

theorem v418731 : ∃ a : 𝓞 K, ℚ⟮(a : K)⟯ = ⊤ ∧ ∀ ι : K →+* ℂ, ‖ι a‖ ≤ 4 * 2 ^ finrank ℚ K * |(discr K : ℝ)| := by
  have d := v560712 K
  have p : (1 : ℝ) ≤ 2 ^ finrank ℚ K * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) d
  obtain ⟨B, hB⟩ : ∃ B : ℝ≥0, (B : ℝ) = 2 * (2 ^ finrank ℚ K * |(discr K : ℝ)|) := ⟨⟨_, by positivity⟩, rfl⟩
  have h : ∀ F : ℝ≥0, 1 ≤ F → minkowskiBound K 1 < F * B := fun F hF => w352937 K 1 hF (by
    rw [Units.val_one, FractionalIdeal.absNorm_one, hB]
    push_cast
    linarith)
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  rcases w.isReal_or_isComplex with hw | hw
  · obtain ⟨a, h1, h2⟩ := exists_primitive_element_lt_of_isReal K hw (h _ (one_le_convexBodyLTFactor K))
    refine ⟨a, h1, fun ι => (h2 (mk ι)).le.trans ?_⟩
    push_cast
    exact max_le (by linarith) (by linarith)
  · obtain ⟨a, h1, h2⟩ := exists_primitive_element_lt_of_isComplex K hw (h _ (one_le_convexBodyLT'Factor K))
    refine ⟨a, h1, fun ι => (h2 (mk ι)).le.trans ?_⟩
    rw [hB]
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩

theorem v163401 {D : ℕ} (w109557 : 0 < D) (y : 𝓞 K) : ∃ z : 𝓞 K, ∀ ι : K →+* ℂ,
    ‖ι ((y - D * z : 𝓞 K) : K)‖ ≤ D * (finrank ℚ K * (4 * 2 ^ finrank ℚ K * |(discr K : ℝ)|) ^ finrank ℚ K) := by
  obtain ⟨a, h1, h2⟩ := v418731 K
  have d := v560712 K
  have p : (1 : ℝ) ≤ 2 ^ finrank ℚ K * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) d
  obtain ⟨pb, e⟩ : ∃ pb : PowerBasis ℚ K, pb.gen = a :=
    ⟨(IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (a : K))).map ((IntermediateField.equivOfEq h1).trans IntermediateField.topEquiv), rfl⟩
  have s := pb.basis.sum_repr ((y : K) / D)
  have D' : (D : K) ≠ 0 := Nat.cast_ne_zero.2 w109557.ne'
  simp only [pb.coe_basis, e, Rat.smul_def] at s
  refine ⟨∑ i : Fin pb.dim, (⌊pb.basis.repr ((y : K) / D) i⌋ : ℤ) * a ^ (i : ℕ), fun ι => ?_⟩
  generalize pb.basis.repr ((y : K) / D) = q at s
  have k : ((y - D * ∑ i : Fin pb.dim, (⌊q i⌋ : ℤ) * a ^ (i : ℕ) : 𝓞 K) : K) = D * ∑ i : Fin pb.dim, ((Int.fract (q i) : ℚ) : K) * (a : K) ^ (i : ℕ) := by
    have : (y : K) = D * ((y : K) / D) := by field_simp
    simp only [Int.fract, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib, mul_sub, s, ← this]
    simp [RingOfIntegers.coe_eq_algebraMap]
  rw [k, map_mul, norm_mul, map_natCast, Complex.norm_natCast, map_sum]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_).trans_eq (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← pb.finrank]))) (by positivity)
  rw [map_mul, map_pow, norm_mul, norm_pow, map_ratCast, Complex.norm_ratCast]
  refine (mul_le_of_le_one_left (by positivity) ?_).trans ((pow_le_pow_left₀ (norm_nonneg _) (h2 ι) _).trans (pow_le_pow_right₀ (by linarith) (i.2.le.trans pb.finrank.ge)))
  rw [abs_of_nonneg (by exact_mod_cast Int.fract_nonneg (q i))]
  exact_mod_cast (Int.fract_lt_one (q i)).le

theorem up {a b c : ℕ} {d : ℝ} (hd : 1 ≤ d) (ha : a ≤ c) (hb : b ≤ c) : a * d ^ b ≤ c * d ^ c :=
  mul_le_mul (Nat.cast_le.2 ha) (pow_le_pow_right₀ hd hb) (by positivity) (by positivity)

end w675311.w812874
