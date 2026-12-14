import P.M30141
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140.v804606
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K]

theorem w830245 {ι : Type*} (s : Finset ι) (f : ι → K) :
    house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, house (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · have h1 : house (1 : K) = 1 := by simpa using house_intCast (K := K) 1
    simp [h1]
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (house_nonneg _))

theorem w787960 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) {B : ℝ} (hM : ∀ i j, IsIntegral ℤ (M i j) ∧ house (M i j) ≤ B) :
    IsIntegral ℤ M.det ∧ house M.det ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι := by
  rw [Matrix.det_apply']
  constructor
  · change _ ∈ integralClosure ℤ K
    refine Subalgebra.sum_mem _ fun σ _ => Subalgebra.mul_mem _ (intCast_mem _ _) ?_
    exact Subalgebra.prod_mem _ fun i _ => (hM _ _).1
  · calc house (∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, M (σ i) i)
        ≤ ∑ σ : Equiv.Perm ι, house (((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, M (σ i) i) :=
          house_sum_le_sum_house _ _
      _ ≤ ∑ _σ : Equiv.Perm ι, B ^ Fintype.card ι := by
          refine Finset.sum_le_sum fun σ _ => ?_
          have hε : house ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
            rw [house_intCast]
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          calc house (((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, M (σ i) i)
              ≤ house ((Equiv.Perm.sign σ : ℤ) : K) * house (∏ i, M (σ i) i) := house_mul_le _ _
            _ ≤ ∏ i, house (M (σ i) i) := by rw [hε, one_mul]; exact w830245 _ _
            _ ≤ ∏ _i : ι, B := Finset.prod_le_prod₀ (fun i _ => house_nonneg _) fun i _ => (hM _
                _).2
            _ = B ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]
      _ = (Fintype.card ι).factorial * B ^ Fintype.card ι := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

theorem w643518 {z : K} (hz : IsIntegral ℤ z) (v : FinitePlace K) :
    v z ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (⟨z, hz⟩ : 𝓞 K)
  rw [← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
  exact h

theorem w965765 {N : ℕ} {x : Fin N → K} (hx : x ≠ 0) :
    w126728 x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

theorem w564437 {N : ℕ} {x : Fin N → K} (hx : x ≠ 0) {c : K} (hc : c ≠ 0) :
    v818239 (c • x) = v818239 x := by
  unfold v818239
  rw [w965765 (smul_ne_zero hc hx), w965765 hx,
    Height.mulHeight_smul_eq_mulHeight _ hc]

theorem w522602 {N : ℕ} {x : Fin N → K} {B : ℝ} (hB1 : 1 ≤ B)
    (h : ∀ i, IsIntegral ℤ (x i) ∧ house (x i) ≤ B) : v818239 x ≤ Real.log B := by
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hB : 0 ≤ B := zero_le_one.trans hB1
  have hinf : ∀ w : InfinitePlace K, w467041 w x ≤ B := fun w =>
    Real.iSup_le (fun i => by
      rw [← w.norm_embedding_eq]
      exact (norm_embedding_le_house _ _).trans (h i).2) hB
  have w855383 : ∀ w : InfinitePlace K, 0 ≤ w467041 w x := fun w =>
    Real.iSup_nonneg fun i => by rw [← w.norm_embedding_eq]; exact norm_nonneg _
  have w179759 : ∀ v : FinitePlace K, w369295 v x ≤ 1 := fun v =>
    Real.iSup_le (fun i => w643518 (h i).1 v) zero_le_one
  have w494229 : ∀ v : FinitePlace K, 0 ≤ w369295 v x := fun v =>
    Real.iSup_nonneg fun i => by
      rw [← FinitePlace.norm_embedding_eq]; exact norm_nonneg _
  have hfp : ∏ᶠ v : FinitePlace K, w369295 v x ≤ 1 := by
    by_cases hs : (fun v : FinitePlace K => w369295 v x).HasFiniteMulSupport
    · calc ∏ᶠ v : FinitePlace K, w369295 v x ≤ ∏ᶠ _v : FinitePlace K, (1 : ℝ) :=
            finprod_le_finprod₀ hs w494229 (by fun_prop) fun v => w179759 v
        _ = 1 := finprod_one
    · rw [finprod_of_not_hasFiniteMulSupport hs]
  have w242605 : 0 ≤ ∏ᶠ v : FinitePlace K, w369295 v x := finprod_nonneg w494229
  have hip : ∏ w : InfinitePlace K, w467041 w x ^ w.mult ≤ B ^ Module.finrank ℚ K := by
    calc ∏ w : InfinitePlace K, w467041 w x ^ w.mult ≤ ∏ w : InfinitePlace K, B ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (w855383 w) _)
            fun w _ => pow_le_pow_left₀ (w855383 w) (hinf w) _
      _ = B ^ Module.finrank ℚ K := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hle : w126728 x ≤ B ^ Module.finrank ℚ K := by
    unfold w126728
    calc (∏ w : InfinitePlace K, w467041 w x ^ w.mult) * ∏ᶠ v : FinitePlace K, w369295 v x
        ≤ B ^ Module.finrank ℚ K * 1 :=
          mul_le_mul hip hfp w242605 (pow_nonneg hB _)
      _ = B ^ Module.finrank ℚ K := mul_one _
  have w499321 : 0 ≤ w126728 x :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (w855383 w) _) w242605
  unfold v818239
  rw [div_le_iff₀ hd]
  rcases w499321.eq_or_lt with h0 | hpos
  · rw [← h0, Real.log_zero]
    exact mul_nonneg (Real.log_nonneg hB1) hd.le
  calc Real.log (w126728 x) ≤ Real.log (B ^ Module.finrank ℚ K) := Real.log_le_log hpos hle
    _ = Real.log B * Module.finrank ℚ K := by rw [Real.log_pow]; ring

theorem w778729 {n k N : ℕ} (hk : 1 ≤ k) (w999132 : k ≤ n) (hN : 1 ≤ N)
    (hN2 : N ≤ 2 ^ n) {h₁ : ℝ} (hh : 0 ≤ h₁) :
    Real.log ((N.factorial : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ N) ≤
      (4 : ℝ) ^ n * n * (h₁ + n) := by
  have w595136 : (0 : ℝ) < N := by exact_mod_cast hN
  have w532320 : (0 : ℝ) < k := by exact_mod_cast hk
  have w629548 : (k : ℝ) ≤ n := by exact_mod_cast w999132
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hk.trans w999132
  have w193780 : (N : ℝ) ≤ 2 ^ n := by exact_mod_cast hN2
  have hfN : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow N)
  have w715245 : Real.log (k.factorial : ℝ) ≤ k * Real.log k := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow k)
  have w587115 : Real.log N ≤ n := by
    have h2 : Real.log N ≤ Real.log ((2 : ℝ) ^ n) := Real.log_le_log w595136 w193780
    rw [Real.log_pow] at h2
    have := Real.log_two_lt_d9
    nlinarith
  have w890963 : Real.log k ≤ n := (Real.log_le_sub_one_of_pos w532320).trans (by linarith)
  have w509919 : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
  have h2n : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by exact_mod_cast hk.trans w999132)
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  have hA : Real.log (k.factorial : ℝ) + k * h₁ ≤ n * n + n * h₁ := by
    have : (k : ℝ) * Real.log k ≤ n * n := by nlinarith
    nlinarith
  calc Real.log (N.factorial : ℝ) + N * (Real.log (k.factorial : ℝ) + k * h₁)
      ≤ N * n + N * (n * n + n * h₁) := by
        have := mul_le_mul_of_nonneg_left w587115 w595136.le
        have := mul_le_mul_of_nonneg_left hA w595136.le
        linarith
    _ = N * (n * (1 + n + h₁)) := by ring
    _ ≤ 2 ^ n * (n * (1 + n + h₁)) := mul_le_mul_of_nonneg_right w193780 (by positivity)
    _ ≤ 2 ^ n * (n * (2 ^ n * (h₁ + n))) := by
        gcongr
        nlinarith
    _ = (4 : ℝ) ^ n * n * (h₁ + n) := by rw [h4]; ring

theorem w142247 : w193761 := by
  intro n R K _ _ L h₁ hL hh T hT
  classical
  obtain ⟨hbot, -, hR⟩ := hT
  set k := Module.finrank K T with hk
  set ω := v633096 (w291105 T) with w151379
  have w999132 : k ≤ n := (Submodule.finrank_le T).trans (Module.finrank_fin_fun K).le
  have w578897 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h0 => hbot (Submodule.finrank_eq_zero.mp h0)
  let N := n.choose k
  have hN1 : 1 ≤ N := Nat.choose_pos w999132
  have hN2 : N ≤ 2 ^ n := Nat.choose_le_two_pow n k
  have w124745 : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
  have w102140 : house (1 : K) = 1 := by simpa using house_intCast (K := K) 1
  unfold v394824
  rw [← w151379]
  by_cases hω : ω = 0
  · rw [hω]
    refine (w522602 le_rfl fun i => ⟨isIntegral_zero, ?_⟩).trans ?_
    · rw [w124745]; exact zero_le_one
    · rw [Real.log_one]; positivity
  set B₁ : ℝ := (k.factorial : ℝ) * Real.exp h₁ ^ k with hB₁
  have w585642 : 1 ≤ B₁ := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k))
    (one_le_pow₀ (Real.one_le_exp hh))
  have w333555 : ∀ (J : Fin k → Fin R) (I : Fin N),
      IsIntegral ℤ (w297561 L J I) ∧ house (w297561 L J I) ≤ B₁ := by
    intro J I
    have h := w787960
      (Matrix.of fun a b : Fin k => L (J b) (w988794 n k I a)) (B := Real.exp h₁)
      fun a b => hL (J b) (w988794 n k I a)
    rw [Fintype.card_fin] at h
    exact h
  let S : Finset (Fin k → Fin R) := Finset.univ.filter fun J => w297561 L J ⬝ᵥ ω = 0
  let F : Matrix S (Fin N) K := fun J => w297561 L J.1
  have hmem : ∀ z, z ∈ w190604 L ω ↔
      ∀ J : Fin k → Fin R, w297561 L J ⬝ᵥ ω = 0 → w297561 L J ⬝ᵥ z = 0 := fun z => Iff.rfl
  have w441061 : LinearMap.ker F.mulVecLin = w190604 L ω := by
    ext z
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hmem]
    constructor
    · intro hz J w513829
      exact congrFun hz ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w513829⟩⟩
    · intro hz
      funext J
      exact hz J.1 (Finset.mem_filter.mp J.2).2
  have w744595 : Module.finrank K (w190604 L ω) = 1 := by
    rw [hR]; exact finrank_span_singleton hω
  have hW : Module.finrank K (Submodule.span K (Set.range F)) + 1 = N := by
    have h := LinearMap.finrank_range_add_finrank_ker F.mulVecLin
    rw [w441061, w744595, Module.finrank_fin_fun] at h
    have h2 : F.rank = Module.finrank K (Submodule.span K (Set.range F)) :=
      F.rank_eq_finrank_span_row
    unfold Matrix.rank at h2
    omega
  obtain ⟨s, hsF, w217322, w935327⟩ := exists_linearIndependent K (Set.range F)
  haveI : Fintype s := ((Set.finite_range F).subset hsF).fintype
  have hcard : Fintype.card s + 1 = N := by
    have h3 := finrank_span_eq_card w935327
    rw [Subtype.range_coe, w217322] at h3
    have h4 : Fintype.card s = Fintype.card {x // x ∈ s} := rfl
    omega
  obtain ⟨j₀, w095346⟩ : ∃ j₀ : Fin N, Pi.single j₀ (1 : K) ∉ Submodule.span K (Set.range F) := by
    by_contra! H
    have htop : Submodule.span K (Set.range F) = ⊤ := by
      rw [eq_top_iff, ← (Pi.basisFun K (Fin N)).span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [Pi.basisFun_apply]
      exact H j
    rw [htop, finrank_top, Module.finrank_fin_fun] at hW
    omega
  let g : Option s → Fin N → K := fun o => Option.casesOn' o (Pi.single j₀ 1) Subtype.val
  have hg : LinearIndependent K g :=
    linearIndependent_option'.mpr ⟨w935327, by rw [Subtype.range_coe, w217322]; exact w095346⟩
  let e : Fin N ≃ Option s :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_option, hcard])
  let A : Matrix (Fin N) (Fin N) K := Matrix.of fun i => g (e i)
  have w557112 : A.det ≠ 0 := by
    have hrows : LinearIndependent K A.row := hg.comp e e.injective
    exact ((Matrix.isUnit_iff_isUnit_det A).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero
  let b : Fin N → K := Pi.single (e.symm none) 1
  let v : Fin N → K := A.cramer b
  have hAv : A *ᵥ v = A.det • b := Matrix.mulVec_cramer A b
  have w908846 : ∀ i, (A *ᵥ v) i = g (e i) ⬝ᵥ v := fun i => rfl
  have hvs : ∀ r ∈ s, r ⬝ᵥ v = 0 := by
    intro r hr
    have h1 := congrFun hAv (e.symm (some ⟨r, hr⟩))
    rw [w908846, Equiv.apply_symm_apply] at h1
    have w713276 : e.symm (some ⟨r, hr⟩) ≠ e.symm none := by simp
    simpa [g, b, w713276] using h1
  have w361038 : v j₀ = A.det := by
    have h1 := congrFun hAv (e.symm none)
    rw [w908846, Equiv.apply_symm_apply] at h1
    simpa [g, b, single_dotProduct] using h1
  have w961853 : v ≠ 0 := fun h => w557112 (by rw [← w361038, h, Pi.zero_apply])
  have w002246 : ∀ w ∈ Submodule.span K s, w ⬝ᵥ v = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact hvs x hx
    | zero => exact zero_dotProduct v
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
  have w910205 : v ∈ w190604 L ω := by
    rw [hmem]
    intro J w513829
    apply w002246
    rw [w217322]
    exact Submodule.subset_span ⟨⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w513829⟩⟩, rfl⟩
  rw [hR] at w910205
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp w910205
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact w961853 (by rw [← hc, zero_smul])
  rw [← w564437 hω hc0, hc]
  have w848036 : ∀ x : K, (x = 0 ∨ x = 1) → IsIntegral ℤ x ∧ house x ≤ B₁ := by
    rintro x (rfl | rfl)
    · exact ⟨isIntegral_zero, by rw [w124745]; linarith⟩
    · exact ⟨isIntegral_one, by rw [w102140]; exact w585642⟩
  have w220496 : ∀ o j, IsIntegral ℤ (g o j) ∧ house (g o j) ≤ B₁ := by
    rintro (_ | ⟨r, hr⟩) j
    · apply w848036
      by_cases hj : j = j₀
      · right; simp [g, hj]
      · left; simp [g, hj]
    · obtain ⟨J, rfl⟩ := hsF hr
      exact w333555 J.1 j
  have w243128 : ∀ j, IsIntegral ℤ (v j) ∧ house (v j) ≤ N.factorial * B₁ ^ N := by
    intro j
    have h := w787960 (A.updateCol j b) (B := B₁) fun i j' => by
      rw [Matrix.updateCol_apply]
      split_ifs
      · apply w848036
        by_cases hi : i = e.symm none
        · right; simp [b, hi]
        · left; simp [b, hi]
      · exact w220496 (e i) j'
    rw [Fintype.card_fin] at h
    show IsIntegral ℤ (A.cramer b j) ∧ house (A.cramer b j) ≤ _
    rw [Matrix.cramer_apply]
    exact h
  have w500740 : 1 ≤ (N.factorial : ℝ) * B₁ ^ N := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)) (one_le_pow₀ w585642)
  exact (w522602 w500740 w243128).trans (w778729 w578897 w999132 hN1 hN2 hh)

end w403962.w560503
