module
public import P.M85490
public import P.M78252

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField NumberField.mixedEmbedding

namespace w121611

variable {K : Type} [Field K] [NumberField K]

theorem w678574 : 1 ≤ |(discr K : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)

def w823137 (K : Type) [Field K] [NumberField K] : ℝ := (minkowskiBound K 1).toReal

def w988536 (K : Type) [Field K] [NumberField K] : ℝ :=
  (w823137 K + 1) / (convexBodyLTFactor K : ℝ)

theorem w224782 : w823137 K =
    (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * √|(discr K : ℝ)| * 2 ^ Module.finrank ℚ K := by
  rw [w823137, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_latticeBasis, mixedEmbedding.finrank]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, Int.norm_eq_abs]

theorem w372579 : w823137 K ≤ 2 ^ Module.finrank ℚ K * √|(discr K : ℝ)| := by
  rw [w224782]
  have h1 : (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * √|(discr K : ℝ)| * 2 ^ Module.finrank ℚ K
      ≤ 1 * √|(discr K : ℝ)| * 2 ^ Module.finrank ℚ K := by gcongr
    _ = 2 ^ Module.finrank ℚ K * √|(discr K : ℝ)| := by ring

theorem w559678 : 0 ≤ w823137 K := ENNReal.toReal_nonneg

theorem w298463 : 0 < (convexBodyLTFactor K : ℝ) := by
  have := convexBodyLTFactor_ne_zero K
  positivity

theorem w947430 : 0 < w988536 K := by
  unfold w988536
  have := w298463 (K := K)
  have := w559678 (K := K)
  positivity

theorem w508822 : w988536 K ≤
    Real.exp (((Module.finrank ℚ K : ℝ) + 1) * (1 + Real.log |(discr K : ℝ)|)) := by
  have hD1 := w678574 (K := K)
  set D := |(discr K : ℝ)| with hD
  set e := Module.finrank ℚ K with he
  have hfac : (1 : ℝ) ≤ (convexBodyLTFactor K : ℝ) := by
    exact_mod_cast one_le_convexBodyLTFactor K
  have hm0 := w559678 (K := K)
  have hL : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hsq : √D ≤ D := by
    calc √D ≤ √(D ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = D := Real.sqrt_sq (by linarith)
  have hp : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  have h1 : w988536 K ≤ w823137 K + 1 := div_le_self (by linarith) hfac
  have h2 : w823137 K + 1 ≤ 2 ^ (e + 1) * D := by
    have := w372579 (K := K)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 ^ e)]
  have h3 : (2 : ℝ) ^ (e + 1) ≤ Real.exp ((e : ℝ) + 1) := by
    have w032940 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    calc (2 : ℝ) ^ (e + 1) ≤ Real.exp 1 ^ (e + 1) := pow_le_pow_left₀ (by norm_num) w032940 _
      _ = Real.exp ((e : ℝ) + 1) := by
          rw [← Real.exp_nat_mul]
          push_cast
          ring_nf
  have h4 : D ≤ Real.exp (((e : ℝ) + 1) * Real.log D) := by
    calc D = Real.exp (Real.log D) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (((e : ℝ) + 1) * Real.log D) := by
          apply Real.exp_le_exp.mpr
          have : (0 : ℝ) ≤ e := Nat.cast_nonneg e
          nlinarith
  calc w988536 K ≤ 2 ^ (e + 1) * D := h1.trans h2
    _ ≤ Real.exp ((e : ℝ) + 1) * Real.exp (((e : ℝ) + 1) * Real.log D) :=
        mul_le_mul h3 h4 (by linarith) (Real.exp_pos _).le
    _ = Real.exp (((e : ℝ) + 1) * (1 + Real.log D)) := by
        rw [← Real.exp_add]
        ring_nf

theorem w589712 (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    minkowskiBound K I = ENNReal.ofReal
      (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
        minkowskiBound K 1 := by
  unfold minkowskiBound
  rw [volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_fractionalIdealLatticeBasis]
  simp [mul_assoc]

theorem w657468 (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    0 < (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) := by
  have h1 : FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
    (map_ne_zero _).mpr I.ne_zero
  have h2 := FractionalIdeal.absNorm_nonneg (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
  have : (0 : ℚ) < FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
    lt_of_le_of_ne h2 (Ne.symm h1)
  exact_mod_cast this

theorem w454637 (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ)
    (f : InfinitePlace K → NNReal)
    (h : (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
        (w823137 K + 1) ≤ (convexBodyLTFactor K : ℝ) * ∏ w, (f w : ℝ) ^ w.mult) :
    ∃ a ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K), a ≠ 0 ∧
      ∀ w : InfinitePlace K, w a < f w := by
  apply exists_ne_zero_mem_ideal_lt
  rw [w589712, convexBodyLT_volume]
  have hfin : minkowskiBound K 1 = ENNReal.ofReal (w823137 K) :=
    (ENNReal.ofReal_toReal (minkowskiBound_lt_top K 1).ne).symm
  have hN := w657468 I
  rw [hfin, ← ENNReal.ofReal_mul hN.le]
  rw [show (convexBodyLTFactor K : ENNReal) * ((∏ w, f w ^ w.mult : NNReal) : ENNReal) =
      ENNReal.ofReal ((convexBodyLTFactor K : ℝ) * ∏ w, (f w : ℝ) ^ w.mult) by
    rw [show (convexBodyLTFactor K : ℝ) * ∏ w, (f w : ℝ) ^ w.mult =
        ((convexBodyLTFactor K * ∏ w, f w ^ w.mult : NNReal) : ℝ) by push_cast; ring,
      ENNReal.ofReal_coe_nnreal]
    simp [ENNReal.coe_mul, convexBodyLTFactor]]
  have hlt : (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
      w823137 K <
      (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
        (w823137 K + 1) := by nlinarith
  rw [ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt' h (lt_of_le_of_lt (by
    have := w559678 (K := K); positivity) hlt))]
  exact lt_of_lt_of_le hlt h

theorem w470051 (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ)
    (g : InfinitePlace K → ℝ) (hg : ∀ w, 0 < g w) :
    ∃ a ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K), a ≠ 0 ∧ ∀ w : InfinitePlace K,
      w a * g w < (w988536 K *
        (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
          ∏ w, g w ^ w.mult) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
  set X := w988536 K *
    (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
      ∏ w, g w ^ w.mult with hX
  have hN := w657468 I
  have hK := w947430 (K := K)
  have hG : 0 < ∏ w, g w ^ w.mult := Finset.prod_pos (fun w _ => pow_pos (hg w) _)
  have w437185 : 0 < X := mul_pos (mul_pos hK hN) hG
  set ρ := X ^ ((Module.finrank ℚ K : ℝ)⁻¹) with w782590
  have hρ : 0 < ρ := Real.rpow_pos_of_pos w437185 _
  have hd : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have w457600 : ρ ^ Module.finrank ℚ K = X := Real.rpow_inv_natCast_pow w437185.le hd
  have w500537 : (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
      (w823137 K + 1) ≤
      (convexBodyLTFactor K : ℝ) * ∏ w, (((ρ / g w).toNNReal : NNReal) : ℝ) ^ w.mult := by
    have w728137 : ∏ w, (((ρ / g w).toNNReal : NNReal) : ℝ) ^ w.mult =
        w988536 K *
          (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) := by
      simp_rw [Real.coe_toNNReal _ (div_pos hρ (hg _)).le, div_pow]
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, w457600, hX]
      field_simp
    rw [w728137]
    apply le_of_eq
    have := w298463 (K := K)
    unfold w988536
    field_simp
  obtain ⟨a, ha, ha0, hw⟩ := w454637 I (fun w => (ρ / g w).toNNReal) w500537
  refine ⟨a, ha, ha0, fun w => ?_⟩
  have := hw w
  rw [Real.coe_toNNReal _ (div_pos hρ (hg w)).le] at this
  rwa [lt_div_iff₀ (hg w)] at this

theorem w687408 (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    ∃ a ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K), a ≠ 0 ∧
      |((Algebra.norm ℚ a : ℚ) : ℝ)| ≤ w988536 K *
        (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) := by
  obtain ⟨a, ha, ha0, hw⟩ := w470051 I (fun _ => 1) (fun _ => one_pos)
  refine ⟨a, ha, ha0, ?_⟩
  simp only [one_pow, Finset.prod_const_one, mul_one] at hw
  have hN := w657468 I
  have hK := w947430 (K := K)
  have hd : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have h1 : ∏ w : InfinitePlace K, w a ^ w.mult ≤
      ∏ w : InfinitePlace K, ((w988536 K *
        (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ)) ^
          ((Module.finrank ℚ K : ℝ)⁻¹)) ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w a) _)
      (fun w _ => pow_le_pow_left₀ (apply_nonneg w a) (hw w).le _)
  rw [InfinitePlace.prod_eq_abs_norm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
    Real.rpow_inv_natCast_pow (mul_pos hK hN).le hd] at h1
  rw [← Rat.cast_abs]
  exact h1

theorem w440858 {n : ℕ} (x : Fin n → K) (z : K) :
    z ∈ FractionalIdeal.spanFinset (𝓞 K) Finset.univ x ↔
      ∃ c : Fin n → 𝓞 K, ∑ i, c i • x i = z := by
  rw [← Submodule.mem_span_range_iff_exists_fun]
  show z ∈ Submodule.span (𝓞 K) (x '' ↑(Finset.univ : Finset (Fin n))) ↔ _
  rw [Finset.coe_univ, Set.image_univ]

theorem w604169 {n : ℕ} (x : Fin n → K) (i : Fin n) :
    x i ∈ FractionalIdeal.spanFinset (𝓞 K) Finset.univ x :=
  (w440858 x _).2 ⟨Pi.single i 1, by simp [Pi.single_apply]⟩

theorem w126740 {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    FractionalIdeal.spanFinset (𝓞 K) Finset.univ x ≠ 0 := by
  rw [Ne, FractionalIdeal.spanFinset_eq_zero]
  intro h
  exact hx (funext fun i => h i (Finset.mem_univ i))

omit [NumberField K] in
theorem w453634 {n : ℕ} (w : InfinitePlace K) (x : Fin n → K) (hx : x ≠ 0) :
    0 < w467041 w x := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (w.pos_iff.2 hj)
    (le_ciSup (f := fun i => w (x i)) (Set.finite_range _).bddAbove j)

omit [NumberField K] in
theorem w692864 {n : ℕ} (w : InfinitePlace K) (x : Fin n → K) (t : K) :
    w467041 w (t • x) = w t * w467041 w x := by
  unfold w467041
  rw [Real.mul_iSup_of_nonneg (apply_nonneg _ _)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]

theorem w686661 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (t : K) :
    w369295 v (t • x) = v t * w369295 v x := by
  unfold w369295
  rw [Real.mul_iSup_of_nonneg (apply_nonneg _ _)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]

theorem w980710 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) : 0 ≤ w369295 v x :=
  Real.iSup_nonneg (fun _ => apply_nonneg v _)

theorem w634876 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (i : Fin n) : v (x i) ≤ w369295 v x :=
  le_ciSup (f := fun i => v (x i)) (Set.finite_range _).bddAbove i

theorem w526688 (v : FinitePlace K) (c : 𝓞 K) : v (algebraMap (𝓞 K) K c) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one K v.maximalIdeal c

theorem w915976 {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (c : Fin n → 𝓞 K) :
    v (∑ i, c i • x i) ≤ w369295 v x := by
  classical
  have key : ∀ s : Finset (Fin n), v (∑ i ∈ s, c i • x i) ≤ w369295 v x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [w980710]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      refine le_trans (FinitePlace.add_le v _ _) (max_le ?_ ih)
      rw [Algebra.smul_def, map_mul]
      calc v (algebraMap (𝓞 K) K (c j)) * v (x j) ≤ 1 * v (x j) :=
            mul_le_mul_of_nonneg_right (w526688 v _) (apply_nonneg _ _)
        _ = v (x j) := one_mul _
        _ ≤ w369295 v x := w634876 v x j
  exact key Finset.univ

theorem w674196 {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : FinitePlace K => w369295 v x) := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
  have hsub : Function.mulSupport (fun v : FinitePlace K => w369295 v x) ⊆
      ⋃ i : {i : Fin n // x i ≠ 0}, Function.mulSupport (fun v : FinitePlace K => v (x i.1)) := by
    intro v w573381
    by_contra hnot
    simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hnot
    apply w573381
    have h1 : ∀ i, v (x i) ≤ 1 := by
      intro i
      by_cases hi : x i = 0
      · rw [hi, map_zero]; exact zero_le_one
      · exact (hnot ⟨i, hi⟩).le
    apply le_antisymm (Real.iSup_le h1 zero_le_one)
    rw [← hnot ⟨j, hj⟩]
    exact w634876 v x j
  exact Set.Finite.subset (Set.finite_iUnion (fun i => FinitePlace.hasFiniteMulSupport i.2)) hsub

theorem w183490 {n : ℕ} (x : Fin n → K) (c : Fin n → 𝓞 K)
    (hz : ∑ i, c i • x i ≠ 0) :
    1 ≤ |((Algebra.norm ℚ (∑ i, c i • x i) : ℚ) : ℝ)| * ∏ᶠ v : FinitePlace K, w369295 v x := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hz
  have hpf := prod_abs_eq_one hz
  rw [InfinitePlace.prod_eq_abs_norm] at hpf
  rw [← hpf, Rat.cast_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport hz) (fun v => apply_nonneg v _)
    (w674196 x hx) (fun v => w915976 v x c)

theorem w506675 {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    ∃ μ : K, μ ≠ 0 ∧ (∀ i, IsIntegral ℤ (μ * x i)) ∧ (∀ w : InfinitePlace K,
      w μ * w467041 w x ≤ (w988536 K ^ 2 * w126728 x) ^ ((Module.finrank ℚ K : ℝ)⁻¹)) ∧
      0 < w126728 x := by
  set a := FractionalIdeal.spanFinset (𝓞 K) Finset.univ x with ha
  have ha0 : a ≠ 0 := w126740 x hx
  set w109143 : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ := Units.mk0 a ha0 with hau
  set w027302 : ℝ := (FractionalIdeal.absNorm a : ℝ) with w440583
  have w984532 : 0 < w027302 := w657468 w109143
  set P : ℝ := ∏ᶠ v : FinitePlace K, w369295 v x with w799076
  have hP : 0 ≤ P := finprod_nonneg (fun v => w980710 v x)
  set m : InfinitePlace K → ℝ := fun w => w467041 w x with w358442
  have hm : ∀ w, 0 < m w := fun w => w453634 w x hx
  have hG : 0 < ∏ w, m w ^ w.mult := Finset.prod_pos (fun w _ => pow_pos (hm w) _)
  have hK := w947430 (K := K)
  have h1 : 1 ≤ w988536 K * w027302 * P := by
    obtain ⟨z, hz, w333658, w830813⟩ := w687408 w109143
    obtain ⟨c, rfl⟩ := (w440858 x z).1 hz
    exact (w183490 x c w333658).trans (mul_le_mul_of_nonneg_right w830813 hP)
  have w094430 : 0 < P := pos_of_mul_pos_right (lt_of_lt_of_le one_pos h1) (mul_pos hK w984532).le
  have w119781 : w126728 x = (∏ w, m w ^ w.mult) * P := rfl
  obtain ⟨t, ht, w846707, w895881⟩ := w470051 w109143⁻¹ m hm
  have w141814 : (FractionalIdeal.absNorm
      ((w109143⁻¹ : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) = w027302⁻¹ := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, Rat.cast_inv]
    rfl
  rw [w141814] at w895881
  set X := w988536 K * w027302⁻¹ * ∏ w, m w ^ w.mult with hX
  have w437185 : 0 < X := mul_pos (mul_pos hK (inv_pos.2 w984532)) hG
  have w948457 : X ≤ w988536 K ^ 2 * w126728 x := by
    rw [w119781]
    have hinv : w027302⁻¹ ≤ w988536 K * P := by
      rw [inv_eq_one_div, div_le_iff₀ w984532]
      calc 1 ≤ w988536 K * w027302 * P := h1
        _ = w988536 K * P * w027302 := by ring
    calc X = w988536 K * (∏ w, m w ^ w.mult) * w027302⁻¹ := by rw [hX]; ring
      _ ≤ w988536 K * (∏ w, m w ^ w.mult) * (w988536            K * P) :=
          mul_le_mul_of_nonneg_left hinv (mul_pos hK hG).le
      _ = w988536 K ^ 2 * ((∏ w, m w ^ w.mult) * P) := by ring
  have hint : ∀ i, IsIntegral ℤ (t * x i) := by
    intro i
    have hmem : t * x i ∈ ((w109143⁻¹ : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) *
          (w109143 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
      FractionalIdeal.mul_mem_mul ht (w604169 x i)
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one] at hmem
    obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).1 hmem
    rw [← hc]
    exact RingOfIntegers.isIntegral_coe c
  refine ⟨t, w846707, hint, fun w => ?_, by rw [w119781]; exact mul_pos hG w094430⟩
  exact (w895881 w).le.trans (Real.rpow_le_rpow w437185.le w948457 (by positivity))

end w121611

theorem w402018 : w975381 w112560 := by
  intro n d K _ _ hd x hx
  subst hd
  obtain ⟨μ, hμ0, hint, hw, hR⟩ := w121611.w506675 x hx
  set s : ℝ := 1 + Real.log |(discr K : ℝ)| with hs
  set κ := w121611.w988536 K with w493070
  have w336326 : 0 < κ := w121611.w947430
  have hD1 := w121611.w678574 (K := K)
  have hs0 : 0 ≤ s := by
    have := Real.log_nonneg hD1
    rw [hs]
    linarith
  have w347896 : κ ≤ Real.exp (((Module.finrank ℚ K : ℝ) + 1) * s) :=
    w121611.w508822
  have hC : ((w112560 (Module.finrank ℚ K) : ℕ) : ℝ) * s =
      ((Module.finrank ℚ K : ℝ) + 1) * s + ((Module.finrank ℚ K : ℝ) + 1) * s := by
    simp only [w112560]
    push_cast
    ring
  have w690720 : κ ^ 2 ≤ Real.exp ((w112560 (Module.finrank ℚ K) : ℝ) * s) := by
    rw [hC, Real.exp_add, sq]
    exact mul_le_mul w347896 w347896 w336326.le (Real.exp_pos _).le
  have w400209 : 1 ≤ Real.exp ((w112560 (Module.finrank ℚ K) : ℝ) * s) :=
    Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hs0)
  have w110546 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  refine ⟨μ, hμ0, hint, fun w => ?_, ?_⟩
  · rw [w121611.w692864, Real.exp_add]
    have w147365 : w126728 x ^ ((Module.finrank ℚ K : ℝ)⁻¹) = Real.exp (v818239 x) := by
      rw [Real.rpow_def_of_pos hR]
      unfold v818239
      rw [div_eq_mul_inv]
    have w495827 : (κ ^ 2) ^ ((Module.finrank ℚ K : ℝ)⁻¹) ≤
        Real.exp ((w112560 (Module.finrank ℚ K) : ℝ) * s) := by
      calc (κ ^ 2) ^ ((Module.finrank ℚ K : ℝ)⁻¹)
          ≤ (Real.exp ((w112560 (Module.finrank ℚ K) : ℝ) * s)) ^
              ((Module.finrank ℚ K : ℝ)⁻¹) :=
            Real.rpow_le_rpow (by positivity) w690720 (by positivity)
        _ ≤ (Real.exp ((w112560 (Module.finrank ℚ K) : ℝ) * s)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le w400209 (inv_le_one_of_one_le₀ w110546)
        _ = Real.exp ((w112560 (Module.finrank ℚ K) : ℝ) * s) := Real.rpow_one _
    calc w μ * w467041 w x ≤ (κ ^ 2 * w126728 x) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := hw w
      _ = w126728 x ^ ((Module.finrank ℚ K : ℝ)⁻¹) * (κ ^ 2) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
          rw [Real.mul_rpow (by positivity) hR.le, mul_comm]
      _ ≤ Real.exp (v818239 x) * Real.exp ((w112560 (Module.finrank ℚ K) : ℝ) * s) :=
          mul_le_mul (le_of_eq w147365) w495827 (by positivity) (Real.exp_pos _).le
  · have hfin : ∏ᶠ v : FinitePlace K, w369295 v (μ • x) =
        (∏ᶠ v : FinitePlace K, v μ) * ∏ᶠ v : FinitePlace K, w369295 v x := by
      simp_rw [w121611.w686661]
      exact finprod_mul_distrib (f := fun v : FinitePlace K => v μ)
        (g := fun v : FinitePlace K => w369295 v x) (FinitePlace.hasFiniteMulSupport hμ0)
        (w121611.w674196 x hx)
    have hpf := prod_abs_eq_one hμ0
    have w736210 : 0 < ∏ w : InfinitePlace K, w467041 w x ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (w121611.w453634 w x hx) _
    have hP0 : 0 ≤ ∏ᶠ v : FinitePlace K, w369295 v x :=
      finprod_nonneg fun v => w121611.w980710 v x
    have w190203 : 0 ≤ ∏ᶠ v : FinitePlace K, v μ := finprod_nonneg fun v => apply_nonneg v μ
    have w840116 : w126728 x = (∏ w : InfinitePlace K, w467041 w x ^ w.mult) *
        ∏ᶠ v : FinitePlace K, w369295 v x := rfl
    have w729139 : (∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ w : InfinitePlace K, w467041 w x ^ w.mult ≤
        κ ^ 2 * w126728 x := by
      calc (∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ w : InfinitePlace K, w467041 w x ^ w.mult
          = ∏ w : InfinitePlace K, (w μ * w467041 w x) ^ w.mult := by
            rw [← Finset.prod_mul_distrib]
            simp_rw [mul_pow]
        _ ≤ ∏ w : InfinitePlace K, ((κ ^ 2 * w126728 x) ^ ((Module.finrank ℚ K : ℝ)⁻¹)) ^ w.mult :=
            Finset.prod_le_prod₀
              (fun w _ => pow_nonneg (mul_nonneg (apply_nonneg _ _)
                (w121611.w453634 w x hx).le) _)
              (fun w _ => pow_le_pow_left₀ (mul_nonneg (apply_nonneg _ _)
                (w121611.w453634 w x hx).le) (hw w) _)
        _ = κ ^ 2 * w126728 x := by
            rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
              Real.rpow_inv_natCast_pow (mul_pos (pow_pos w336326 2) hR).le Module.finrank_pos.ne']
    have w729679 : ∏ w : InfinitePlace K, w μ ^ w.mult ≤ κ ^ 2 * ∏ᶠ v : FinitePlace K, w369295 v x := by
      refine le_of_mul_le_mul_right ?_ w736210
      calc (∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ w : InfinitePlace K, w467041 w x ^ w.mult
          ≤ κ ^ 2 * w126728 x := w729139
        _ = κ ^ 2 * (∏ᶠ v : FinitePlace K, w369295 v x) *
            ∏ w : InfinitePlace K, w467041 w x ^ w.mult := by rw [w840116]; ring
    have hE : Real.exp (-((w112560 (Module.finrank ℚ K) : ℝ) * s)) * κ ^ 2 ≤ 1 := by
      rw [Real.exp_neg]
      calc (Real.exp ((w112560 (Module.finrank ℚ K) : ℝ) * s))⁻¹ * κ ^ 2
          ≤ (Real.exp ((w112560 (Module.finrank ℚ K) : ℝ) * s))⁻¹ *
              Real.exp ((w112560 (Module.finrank ℚ K) : ℝ) * s) :=
            mul_le_mul_of_nonneg_left w690720 (inv_nonneg.2 (Real.exp_pos _).le)
        _ = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
    rw [hfin]
    calc Real.exp (-((w112560 (Module.finrank ℚ K) : ℝ) * s))
        = Real.exp (-((w112560 (Module.finrank ℚ K) : ℝ) * s)) *
            ((∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ᶠ v : FinitePlace K, v μ) := by
          rw [hpf, mul_one]
      _ ≤ Real.exp (-((w112560 (Module.finrank ℚ K) : ℝ) * s)) *
            (κ ^ 2 * (∏ᶠ v : FinitePlace K, w369295 v x) * ∏ᶠ v : FinitePlace K, v μ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w729679 w190203) (Real.exp_pos _).le
      _ = (Real.exp (-((w112560 (Module.finrank ℚ K) : ℝ) * s)) * κ ^ 2) *
            ((∏ᶠ v : FinitePlace K, w369295 v x) * ∏ᶠ v : FinitePlace K, v μ) := by ring
      _ ≤ 1 * ((∏ᶠ v : FinitePlace K, w369295 v x) * ∏ᶠ v : FinitePlace K, v μ) :=
          mul_le_mul_of_nonneg_right hE (mul_nonneg hP0 w190203)
      _ = (∏ᶠ v : FinitePlace K, v μ) * ∏ᶠ v : FinitePlace K, w369295 v x := by ring

end w439130.v447140.v804606
