import P.M99340
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140.v804606
open _root_.NumberField Matrix Finset

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem w981394 {A : Type*} [CommRing A] [Nontrivial A] (abv : AbsoluteValue A ℝ)
    (Y : Matrix (Fin n) (Fin n) A) (c l : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (hl : ∀ j, 0 ≤ l j)
    (hY : ∀ i j, abv (Y i j) ≤ c i * l j) :
    abv Y.det ≤ n.factorial * ((∏ i, c i) * ∏ j, l j) := by
  calc abv Y.det = abv (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i, Y (σ i) i) :=
        congr_arg abv (det_apply _)
    _ ≤ ∑ σ : Equiv.Perm (Fin n), abv (Equiv.Perm.sign σ • ∏ i, Y (σ i) i) := abv.sum_le _ _
    _ = ∑ σ : Equiv.Perm (Fin n), ∏ i, abv (Y (σ i) i) :=
        sum_congr rfl fun σ _ => by rw [abv.map_units_int_smul, abv.map_prod]
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ∏ i, (c (σ i) * l i) :=
        sum_le_sum fun σ _ => prod_le_prod₀ (fun i _ => abv.nonneg _) fun i _ => hY _ _
    _ = ∑ _σ : Equiv.Perm (Fin n), (∏ i, c i) * ∏ j, l j := by
        refine sum_congr rfl fun σ _ => ?_
        rw [prod_mul_distrib, Equiv.prod_comp σ c]
    _ = n.factorial * ((∏ i, c i) * ∏ j, l j) := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private theorem w266678 (v : FinitePlace K) {ι : Type*} (s : Finset ι) (f : ι → K) (M :
    ℝ)
    (hM : 0 ≤ M) (hf : ∀ i ∈ s, v (f i) ≤ M) : v (∑ i ∈ s, f i) ≤ M :=
  Finset.sum_induction f (fun y => v y ≤ M)
    (fun p q hp hq => (FinitePlace.add_le v p q).trans (max_le hp hq)) (by simpa using hM) hf

private theorem w007889 (v : FinitePlace K) (Y : Matrix (Fin n) (Fin n) K) (c : Fin n →
    ℝ)
    (hc : ∀ i, 0 ≤ c i) (hY : ∀ i j, v (Y i j) ≤ c i) : v Y.det ≤ ∏ i, c i := by
  rw [det_apply]
  refine w266678 v _ _ _ (prod_nonneg fun i _ => hc i) fun σ _ => ?_
  rw [FinitePlace.coe_apply, AbsoluteValue.map_units_int_smul, AbsoluteValue.map_prod]
  calc ∏ i, v.val (Y (σ i) i) ≤ ∏ i, c (σ i) :=
        prod_le_prod₀ (fun i _ => v.val.nonneg _) fun i _ => hY _ _
    _ = ∏ i, c i := Equiv.prod_comp σ c

theorem w565907 {ι : Type*} (f : ι → ℝ) (hf : Function.HasFiniteMulSupport f)
    (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) (T : Finset ι) : ∏ᶠ i, f i ≤ ∏ i ∈ T, f i := by
  classical
  have hsub : Function.mulSupport f ⊆ ↑(T ∪ Set.Finite.toFinset hf) := fun i hi =>
    Finset.mem_coe.2 (Finset.mem_union_right _ ((Set.Finite.mem_toFinset hf).2 hi))
  rw [finprod_eq_prod_of_mulSupport_subset f hsub,
    ← prod_sdiff (subset_union_left : T ⊆ T ∪ Set.Finite.toFinset hf)]
  exact mul_le_of_le_one_left (prod_nonneg fun i _ => h0 i)
    (prod_le_one₀ (fun i _ => h0 i) fun i _ => h1 i)

private theorem w038942 (v : FinitePlace K) {α : K} (hα : IsIntegral ℤ α) : v α ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (⟨α, hα⟩ : 𝓞 K)
  rw [FinitePlace.norm_embedding_eq] at h
  exact h

theorem w439727 (v : FinitePlace K) : 1 < w131120 v := by
  unfold w131120
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal

omit [NumberField K] in
theorem w193688 (M : Matrix (Fin n) (Fin n) K) (hM : ∀ i j, IsIntegral ℤ (M i j)) :
    IsIntegral ℤ M.det := by
  let M' : Matrix (Fin n) (Fin n) (𝓞 K) := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have w432643 : M = (algebraMap (𝓞 K) K).mapMatrix M' := by ext i j; rfl
  rw [w432643, ← RingHom.map_det]
  exact RingOfIntegers.isIntegral_coe _

private theorem w505520 {α : K} (hα : IsIntegral ℤ α) (h0 : α ≠ 0) :
    1 ≤ ∏ w : InfinitePlace K, w α ^ w.mult := by
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hα)
  have w713276 : Algebra.norm ℚ α ≠ 0 := Algebra.norm_ne_zero_iff.mpr h0
  rw [InfinitePlace.prod_eq_abs_norm, ← hz]
  rw [← hz] at w713276
  have w333658 : z ≠ 0 := by
    rintro rfl
    exact w713276 (map_zero _)
  have h1 : (1 : ℤ) ≤ |z| := Int.one_le_abs w333658
  simp only [eq_intCast]
  exact_mod_cast h1

private theorem w843872 {α : K} (hα : IsIntegral ℤ α) (h0 : α ≠ 0) {H : ℝ} (hH : 1 ≤ H)
    (hw : ∀ w : InfinitePlace K, w α ≤ H) (w₀ : InfinitePlace K) :
    1 ≤ H ^ Module.finrank ℚ K * w₀ α ^ w₀.mult := by
  classical
  have h1 := w505520 hα h0
  rw [← Finset.mul_prod_erase univ (fun w : InfinitePlace K => w α ^ w.mult) (mem_univ w₀)] at h1
  have h2 : ∏ w ∈ univ.erase w₀, w α ^ w.mult ≤ H ^ Module.finrank ℚ K := by
    calc ∏ w ∈ univ.erase w₀, w α ^ w.mult ≤ ∏ w ∈ univ.erase w₀, H ^ w.mult :=
          prod_le_prod₀ (fun w _ => pow_nonneg (w.1.nonneg _) _)
            fun w _ => pow_le_pow_left₀ (w.1.nonneg _) (hw w) _
      _ = H ^ ∑ w ∈ univ.erase w₀, w.mult := prod_pow_eq_pow_sum _ _ _
      _ ≤ H ^ ∑ w : InfinitePlace K, w.mult :=
          pow_le_pow_right₀ hH (sum_le_sum_of_subset (erase_subset _ _))
      _ = H ^ Module.finrank ℚ K := by rw [InfinitePlace.sum_mult_eq]
  calc (1 : ℝ) ≤ w₀ α ^ w₀.mult * ∏ w ∈ univ.erase w₀, w α ^ w.mult := h1
    _ ≤ w₀ α ^ w₀.mult * H ^ Module.finrank ℚ K :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg (w₀.1.nonneg _) _)
    _ = H ^ Module.finrank ℚ K * w₀ α ^ w₀.mult := mul_comm _ _

private theorem w012650 {α : K} (h0 : α ≠ 0) :
    ∏ᶠ v : FinitePlace K, v α = (∏ w : InfinitePlace K, w α ^ w.mult)⁻¹ := by
  rw [FinitePlace.prod_eq_inv_abs_norm h0, InfinitePlace.prod_eq_abs_norm]
  push_cast
  rfl

private theorem w331291 {α : K} (hα : IsIntegral ℤ α) (h0 : α ≠ 0) {H : ℝ} (hH : 1 ≤ H)
    (hw : ∀ w : InfinitePlace K, w α ≤ H) (S : Finset (FinitePlace K)) :
    1 ≤ H ^ Module.finrank ℚ K * ∏ v ∈ S, v α := by
  have hF := w565907 (fun v : FinitePlace K => v α)
    (FinitePlace.hasFiniteMulSupport h0) (fun v => v.val.nonneg _)
    (fun v => w038942 v hα) S
  rw [w012650 h0] at hF
  have hP : ∏ w : InfinitePlace K, w α ^ w.mult ≤ H ^ Module.finrank ℚ K := by
    calc ∏ w : InfinitePlace K, w α ^ w.mult ≤ ∏ w : InfinitePlace K, H ^ w.mult :=
          prod_le_prod₀ (fun w _ => pow_nonneg (w.1.nonneg _) _)
            fun w _ => pow_le_pow_left₀ (w.1.nonneg _) (hw w) _
      _ = H ^ Module.finrank ℚ K := by rw [prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hpos : 0 < ∏ w : InfinitePlace K, w α ^ w.mult :=
    lt_of_lt_of_le one_pos (w505520 hα h0)
  calc (1 : ℝ) = (∏ w : InfinitePlace K, w α ^ w.mult) * (∏ w : InfinitePlace K, w α ^ w.mult)⁻¹ :=
        (mul_inv_cancel₀ hpos.ne').symm
    _ ≤ H ^ Module.finrank ℚ K * ∏ v ∈ S, v α :=
        mul_le_mul hP hF (inv_nonneg.2 hpos.le) (pow_nonneg (by linarith) _)

theorem w383582 (A : w911996 K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K) :
    0 ≤ w121485 A b z :=
  Real.iSup_nonneg fun w => Real.iSup_nonneg fun i =>
    mul_nonneg (Real.exp_pos _).le (w.1.nonneg _)

private theorem w136175 (A : w911996 K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n
    → K)
    (w : InfinitePlace K) (i : Fin n) :
    w ((A.inf w *ᵥ z) i) ≤ Real.exp (b w i) * w121485 A b z := by
  have h := mul_le_mul_of_nonneg_left (w889351 A b z w i) (Real.exp_pos (b w i)).le
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h

theorem w262757 (A : w911996 K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ)
    (hS : w226327 A a b x lam) :
    (∏ w : InfinitePlace K, w (A.inf w).det ^ w.mult) * (∏ v ∈ A.T, v (A.fin v).det) *
        ∏ v ∈ A.T, ∏ i, w131120 v ^ a v i ≤
      (n.factorial : ℝ) ^ Module.finrank ℚ K *
        Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) *
        (∏ j, lam j) ^ Module.finrank ℚ K := by
  classical
  obtain ⟨hli, hk⟩ := hS
  set X : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x j i with hX
  have w815779 : IsUnit X := (linearIndependent_cols_iff_isUnit (A := X)).mp hli
  have hδ : X.det ≠ 0 := ((isUnit_iff_isUnit_det X).mp w815779).ne_zero
  have w841084 : IsIntegral ℤ X.det := w193688 X fun i j => (hk j).1.1 i
  have w740422 : ∀ j, 0 ≤ lam j := fun j => by rw [(hk j).2.1]; exact w383582 _ _ _
  have hmul : ∀ (M : Matrix (Fin n) (Fin n) K) i j, (M * X) i j = (M *ᵥ x j) i := by
    intro M i j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hX]
  have hinf : ∀ w : InfinitePlace K, w (A.inf w).det * w X.det ≤
      n.factorial * (Real.exp (∑ i, b w i) * ∏ j, lam j) := by
    intro w
    rw [← map_mul, ← det_mul]
    have h := w981394 w.1 (A.inf w * X) (fun i => Real.exp (b w i)) lam
      (fun i => (Real.exp_pos _).le) w740422 fun i j => by
        rw [hmul, (hk j).2.1]
        exact w136175 A b (x j) w i
    rwa [← Real.exp_sum] at h
  have hfin : ∀ v ∈ A.T, v (A.fin v).det * v X.det ≤ ∏ i, (w131120 v ^ a v i)⁻¹ := by
    intro v w573381
    rw [← map_mul, ← det_mul]
    refine w007889 v _ _ (fun i => inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg _) _))
      fun i j => ?_
    rw [hmul]
    have h := (hk j).1.2 v w573381 i
    rwa [_root_.zpow_neg, zpow_natCast] at h
  set w123052 := ∏ w : InfinitePlace K, w X.det ^ w.mult with w849476
  set w492927 := ∏ v ∈ A.T, v X.det with w493560
  set PT := ∏ v ∈ A.T, v (A.fin v).det with w790002
  set NT := ∏ v ∈ A.T, ∏ i, w131120 v ^ a v i with w690640
  have w635840 : 0 < w123052 := lt_of_lt_of_le one_pos (w505520 w841084 hδ)
  have hF : w123052⁻¹ ≤ w492927 := by
    have h := w565907 (fun v : FinitePlace K => v X.det)
      (FinitePlace.hasFiniteMulSupport hδ) (fun v => v.val.nonneg _)
      (fun v => w038942 v w841084) A.T
    rwa [w012650 hδ] at h
  have w903080 : 0 < NT := prod_pos fun v _ => prod_pos fun i _ =>
    pow_pos (lt_trans one_pos (w439727 v)) _
  have w423080 : 0 ≤ PT := prod_nonneg fun v _ => v.val.nonneg _
  have w736504 : PT * w492927 ≤ NT⁻¹ := by
    rw [w790002, w493560, ← prod_mul_distrib, w690640, ← prod_inv_distrib]
    refine prod_le_prod₀ (fun v _ => mul_nonneg (v.val.nonneg _) (v.val.nonneg _)) fun v w573381 => ?_
    rw [← prod_inv_distrib]
    exact hfin v w573381
  have w665134 : PT * NT ≤ w123052 := by
    have h1 : PT * NT * w123052⁻¹ ≤ 1 := by
      calc PT * NT * w123052⁻¹ ≤ PT * NT * w492927 :=
            mul_le_mul_of_nonneg_left hF (mul_nonneg w423080 w903080.le)
        _ = (PT * w492927) * NT := by ring
        _ ≤ NT⁻¹ * NT := mul_le_mul_of_nonneg_right w736504 w903080.le
        _ = 1 := inv_mul_cancel₀ w903080.ne'
    have h2 := mul_le_mul_of_nonneg_right h1 w635840.le
    rwa [mul_assoc, inv_mul_cancel₀ w635840.ne', mul_one, one_mul] at h2
  have w926984 : (∏ w : InfinitePlace K, w (A.inf w).det ^ w.mult) * w123052 ≤
      ∏ w : InfinitePlace K,
        ((n.factorial : ℝ) * (Real.exp (∑ i, b w i) * ∏ j, lam j)) ^ w.mult := by
    rw [w849476, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun w _ => mul_nonneg (pow_nonneg (w.1.nonneg _) _)
      (pow_nonneg (w.1.nonneg _) _)) fun w _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (w.1.nonneg _) (w.1.nonneg _)) (hinf w) _
  have w596486 : ∏ w : InfinitePlace K,
        ((n.factorial : ℝ) * (Real.exp (∑ i, b w i) * ∏ j, lam j)) ^ w.mult =
      (n.factorial : ℝ) ^ Module.finrank ℚ K *
        Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) *
        (∏ j, lam j) ^ Module.finrank ℚ K := by
    simp_rw [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      ← Real.exp_nat_mul, ← Real.exp_sum]
    ring
  calc (∏ w : InfinitePlace K, w (A.inf w).det ^ w.mult) * PT * NT
      = (∏ w : InfinitePlace K, w (A.inf w).det ^ w.mult) * (PT * NT) := by ring
    _ ≤ (∏ w : InfinitePlace K, w (A.inf w).det ^ w.mult) * w123052 :=
        mul_le_mul_of_nonneg_left w665134 (prod_nonneg fun w _ => pow_nonneg (w.1.nonneg _) _)
    _ ≤ _ := w926984
    _ = _ := w596486

private theorem w471150 {R : ℕ} {L : Fin R → Fin n → K} {h₁ : ℝ} (hL : w107569 L h₁)
    (J : Fin n → Fin R) (w : InfinitePlace K) :
    w (Matrix.of fun i j => L (J i) j).det ≤ n.factorial * Real.exp (n * h₁) := by
  have h := det_le (A := Matrix.of fun i j => L (J i) j) (abv := w.1) (x := Real.exp h₁)
    fun i j => by
      calc w.1 (L (J i) j) = ‖w.embedding (L (J i) j)‖ :=
            (InfinitePlace.norm_embedding_eq w _).symm
        _ ≤ house (L (J i) j) := norm_embedding_le_house _ _
        _ ≤ Real.exp h₁ := (hL (J i) j).2
  rw [Fintype.card_fin, nsmul_eq_mul, ← Real.exp_nat_mul] at h
  exact h

theorem w927247 {R : ℕ} (L : Fin R → Fin n → K) (h₁ : ℝ) (hL : w107569 L h₁)
    (hh : 0 ≤ h₁) (T : Finset (FinitePlace K)) (w254510 : InfinitePlace K → Fin n → Fin R)
    (w461042 : FinitePlace K → Fin n → Fin R) (hF : v249888 L T w254510 w461042) :
    1 ≤ ((n.factorial : ℝ) * Real.exp (n * h₁)) ^
        (Module.finrank ℚ K * Module.finrank ℚ K + Module.finrank ℚ K * R ^ n) *
      ((∏ w : InfinitePlace K, w ((w911996.w539137 L T w254510 w461042).inf w).det ^ w.mult) *
        ∏ v ∈ T, v ((w911996.w539137 L T w254510 w461042).fin v).det) := by
  classical
  set d := Module.finrank ℚ K with hd
  set H : ℝ := n.factorial * Real.exp (n * h₁) with hH
  have w119855 : 1 ≤ H := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n))
    (Real.one_le_exp (by positivity))
  have w557112 : ∀ J : Fin n → Fin R, ((∃ w : InfinitePlace K, w254510 w = J) ∨ ∃ v ∈ T, w461042 v = J) →
      (Matrix.of fun i j => L (J i) j).det ≠ 0 := by
    rintro J (⟨w, rfl⟩ | ⟨v, w573381, rfl⟩)
    · exact ((isUnit_iff_isUnit_det _).mp ((linearIndependent_rows_iff_isUnit
        (A := Matrix.of fun i j => L (w254510 w i) j)).mp (hF.1 w))).ne_zero
    · exact ((isUnit_iff_isUnit_det _).mp ((linearIndependent_rows_iff_isUnit
        (A := Matrix.of fun i j => L (w461042 v i) j)).mp (hF.2 v w573381))).ne_zero
  have hint : ∀ J : Fin n → Fin R, IsIntegral ℤ (Matrix.of fun i j => L (J i) j).det :=
    fun J => w193688 _ fun i j => (hL (J i) j).1
  have hcard : Fintype.card (InfinitePlace K) ≤ d := by
    rw [hd, ← InfinitePlace.sum_mult_eq, Fintype.card_eq_sum_ones]
    exact sum_le_sum fun w _ => Nat.succ_le_of_lt InfinitePlace.mult_pos
  have hI : 1 ≤ H ^ (d * d) *
      ∏ w : InfinitePlace K, w ((w911996.w539137 L T w254510 w461042).inf w).det ^ w.mult := by
    have h1 : ∀ w : InfinitePlace K,
        1 ≤ H ^ d * w ((w911996.w539137 L T w254510 w461042).inf w).det ^ w.mult :=
      fun w => w843872 (hint (w254510 w)) (w557112 _ (Or.inl ⟨w, rfl⟩)) w119855
        (fun w' => w471150 hL (w254510 w) w') w
    have h2 : (1 : ℝ) ≤ ∏ w : InfinitePlace K,
        H ^ d * w ((w911996.w539137 L T w254510 w461042).inf w).det ^ w.mult := by
      exact one_le_prod₀ fun w _ => h1 w
    calc (1 : ℝ) ≤ ∏ w : InfinitePlace K,
          H ^ d * w ((w911996.w539137 L T w254510 w461042).inf w).det ^ w.mult := h2
      _ = (H ^ d) ^ Fintype.card (InfinitePlace K) *
          ∏ w : InfinitePlace K, w ((w911996.w539137 L T w254510 w461042).inf w).det ^ w.mult := by
          rw [prod_mul_distrib, prod_const, card_univ]
      _ ≤ H ^ (d * d) *
          ∏ w : InfinitePlace K, w ((w911996.w539137 L T w254510 w461042).inf w).det ^ w.mult := by
          refine mul_le_mul_of_nonneg_right ?_
            (prod_nonneg fun w _ => pow_nonneg (w.1.nonneg _) _)
          rw [← pow_mul]
          exact pow_le_pow_right₀ w119855 (Nat.mul_le_mul_left _ hcard)
  have hT : 1 ≤ H ^ (d * R ^ n) * ∏ v ∈ T, v ((w911996.w539137 L T w254510 w461042).fin v).det := by
    set α : (Fin n → Fin R) → K := fun J => (Matrix.of fun i j => L (J i) j).det with hα
    have w423081 : ∏ v ∈ T, v ((w911996.w539137 L T w254510 w461042).fin v).det =
        ∏ J ∈ T.image w461042, ∏ v ∈ T with w461042 v = J, v (α J) := by
      rw [← prod_fiberwise_of_maps_to (g := w461042) (t := T.image w461042)
        (fun v w573381 => mem_image_of_mem w461042 w573381)]
      refine prod_congr rfl fun J _ => prod_congr rfl fun v w573381 => ?_
      show v (Matrix.of fun i j => L (w461042 v i) j).det = v (α J)
      rw [(mem_filter.1 w573381).2]
    have w513829 : ∀ J ∈ T.image w461042, 1 ≤ H ^ d * ∏ v ∈ T with w461042 v = J, v (α J) := by
      intro J w513829
      obtain ⟨v, w573381, rfl⟩ := mem_image.1 w513829
      exact w331291 (hint (w461042 v)) (w557112 _ (Or.inr ⟨v, w573381, rfl⟩)) w119855
        (fun w => w471150 hL (w461042 v) w) _
    have h2 : (1 : ℝ) ≤ ∏ J ∈ T.image w461042, H ^ d * ∏ v ∈ T with w461042 v = J, v (α J) := by
      exact one_le_prod₀ w513829
    have w990578 : (T.image w461042).card ≤ R ^ n := by
      calc (T.image w461042).card ≤ Fintype.card (Fin n → Fin R) := card_le_univ _
        _ = R ^ n := by simp [Fintype.card_fun, Fintype.card_fin]
    rw [w423081]
    calc (1 : ℝ) ≤ ∏ J ∈ T.image w461042, H ^ d * ∏ v ∈ T with w461042 v = J, v (α J) := h2
      _ = (H ^ d) ^ (T.image w461042).card *
          ∏ J ∈ T.image w461042, ∏ v ∈ T with w461042 v = J, v (α J) := by
          rw [prod_mul_distrib, prod_const]
      _ ≤ H ^ (d * R ^ n) * ∏ J ∈ T.image w461042, ∏ v ∈ T with w461042 v = J, v (α J) := by
          refine mul_le_mul_of_nonneg_right ?_
            (prod_nonneg fun J _ => prod_nonneg fun v _ => v.val.nonneg _)
          rw [← pow_mul]
          exact pow_le_pow_right₀ w119855 (Nat.mul_le_mul_left _ w990578)
  calc (1 : ℝ) ≤ (H ^ (d * d) *
        ∏ w : InfinitePlace K, w ((w911996.w539137 L T w254510 w461042).inf w).det ^ w.mult) *
        (H ^ (d * R ^ n) * ∏ v ∈ T, v ((w911996.w539137 L T w254510 w461042).fin v).det) :=
        one_le_mul_of_one_le_of_one_le hI hT
    _ = _ := by rw [pow_add]; ring

end w403962.w560503
