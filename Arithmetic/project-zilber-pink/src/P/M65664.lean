import P.M93254
set_option autoImplicit false
noncomputable section
namespace w581521.E.w025729
open Matrix NumberField MeasureTheory NumberField.mixedEmbedding
open scoped Pointwise NNReal ENNReal
variable {K : Type} [Field K] [NumberField K]

theorem w374965 {ι : Type} [Fintype ι] {a : ι → K} (h : a ≠ 0) :
    (fun v : FinitePlace K => ⨆ i, v (a i)).HasFiniteMulSupport := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have : Nonempty ι := ⟨i⟩
  refine (Set.finite_iUnion fun j : {j // a j ≠ 0} => FinitePlace.hasFiniteMulSupport j.2).subset fun v w573381 =>
    by_contra fun c => w573381 ?_
  simp only [Set.mem_iUnion, not_exists, Function.mem_mulSupport, not_not] at c
  refine le_antisymm (ciSup_le fun j => ?_) ((c ⟨i, hi⟩).ge.trans (Finite.le_ciSup (fun j => v (a j)) i))
  by_cases z : a j = 0
  · simp [z]
  · exact (c ⟨j, z⟩).le

theorem v665726 {ι : Type} [Fintype ι] {a x : ι → K} {H : ℝ} (ha : Height.logHeight a ≤ H * Module.finrank ℚ K)
    (hx : ∀ j, IsIntegral ℤ (x j)) (h : ∀ φ : K →+* ℂ, ‖φ (a ⬝ᵥ x)‖ ≤ (⨆ j, ‖φ (a j)‖) * (Real.exp (-H) / 2)) : a ⬝ᵥ x = 0 := by
  by_cases a0 : a = 0
  · simp [a0]
  by_contra z
  obtain ⟨i, -⟩ := Function.ne_iff.1 a0
  have : Nonempty ι := ⟨i⟩
  have f : ∏ᶠ v : FinitePlace K, v (a ⬝ᵥ x) ≤ ∏ᶠ v : FinitePlace K, ⨆ j, v (a j) :=
    finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport z) (fun v => apply_nonneg v _) (w374965 a0) fun v => by
      refine Finset.sum_induction _ (fun y => v y ≤ ⨆ j, v (a j)) (fun y y' p p' => (v.add_le y y').trans (max_le p p'))
        (by rw [map_zero]; exact Real.iSup_nonneg fun j => apply_nonneg v _) fun j _ => ?_
      rw [map_mul]
      refine (mul_le_of_le_one_right (apply_nonneg v _) ?_).trans (Finite.le_ciSup (fun j => v (a j)) j)
      rw [← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one K v.maximalIdeal (⟨x j, hx j⟩ : 𝓞 K)
  have g : ∏ w : InfinitePlace K, w (a ⬝ᵥ x) ^ w.mult ≤
      (∏ w : InfinitePlace K, (⨆ j, w (a j)) ^ w.mult) * (Real.exp (-H) / 2) ^ Module.finrank ℚ K := by
    rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w _) _) fun w _ => ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (apply_nonneg w _) ?_ _
    simpa only [InfinitePlace.norm_embedding_eq] using h w.embedding
  have e := (prod_abs_eq_one z).ge.trans (mul_le_mul g f (finprod_nonneg fun v => apply_nonneg v _)
    ((Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _).trans g))
  rw [mul_right_comm, ← mulHeight_eq a0, ← Real.exp_log (Height.mulHeight_pos a), ← Height.logHeight_eq_log_mulHeight, div_pow,
    ← Real.exp_nat_mul, ← mul_div_assoc, ← Real.exp_add, one_le_div (by positivity)] at e
  have : (1 : ℝ) < 2 ^ Module.finrank ℚ K := one_lt_pow₀ one_lt_two Module.finrank_pos.ne'
  have := Real.exp_le_one_iff.2 (show Height.logHeight a + Module.finrank ℚ K * -H ≤ 0 by linarith)
  linarith

theorem v655071 (b : ℝ≥0) : ∃ S : Finset K, (∀ x ∈ S, IsIntegral ℤ x ∧ ∀ φ : K →+* ℂ, ‖φ x‖ ≤ 2 * b) ∧
    (b : ℝ) ^ Module.finrank ℚ K ≤ S.card * √|(discr K : ℝ)| := by
  classical
  have fin := Embeddings.finite_of_norm_le K ℂ (2 * b : ℝ)
  refine ⟨fin.toFinset, fun x hx => fin.mem_toFinset.1 hx, ?_⟩
  let T := convexBodyLT K fun _ => b
  have w377402 : MeasurableSet T := (MeasurableSet.univ_pi fun _ => measurableSet_ball).prod
    (MeasurableSet.univ_pi fun _ => measurableSet_ball)
  have w905124 : ∀ x ∈ T, ∀ w, normAtPlace w x < b := fun x hx w => by
    by_cases r : w.IsReal
    · rw [normAtPlace_apply_of_isReal r]; exact mem_ball_zero_iff.1 (hx.1 ⟨w, r⟩ trivial)
    · rw [normAtPlace_apply_of_isComplex (InfinitePlace.not_isReal_iff_isComplex.1 r)]
      exact mem_ball_zero_iff.1 (hx.2 ⟨w, _⟩ trivial)
  let L := (mixedEmbedding.integerLattice K).toAddSubgroup
  have F : IsAddFundamentalDomain L (ZSpan.fundamentalDomain (latticeBasis K)) volume := fundamentalDomain_integerLattice K
  have : Countable (𝓞 K) := (RingOfIntegers.basis K).equivFun.toEquiv.countable_iff.2 inferInstance
  have : Countable L := (Set.countable_range _).to_subtype
  have key : volume T ≤ fin.toFinset.card * volume (ZSpan.fundamentalDomain (latticeBasis K)) := by
    rw [← lintegral_indicator_one w377402, F.lintegral_eq_tsum'' (T.indicator 1), ← lintegral_tsum (f := fun (g : L) x => T.indicator 1 (g +ᵥ x)) fun g =>
      ((measurable_one.indicator w377402).comp (measurable_const_vadd g)).aemeasurable, ← setLIntegral_const]
    refine lintegral_mono fun x => ?_
    have e : ∑' g : L, T.indicator (1 : mixedSpace K → ℝ≥0∞) (g +ᵥ x) =
        ∑' _ : {g : L | g +ᵥ x ∈ T}, (1 : ℝ≥0∞) := by
      rw [tsum_subtype _ fun _ => (1 : ℝ≥0∞)]
      exact tsum_congr fun g => rfl
    refine e.le.trans ?_
    rw [ENNReal.tsum_set_one, ← ENat.toENNReal_coe, ENat.toENNReal_le, ← Set.encard_coe_eq_coe_finsetCard, fin.coe_toFinset]
    rcases Set.eq_empty_or_nonempty {g : L | g +ᵥ x ∈ T} with h | ⟨g₀, h₀⟩
    · simp [h]
    choose u hu using fun g : L => g.2
    have hu' : ∀ g, mixedEmbedding K (u g) = g.1 := hu
    refine Set.encard_le_encard_of_injOn (f := fun g => (u g : K) - u g₀) (fun g hg => ⟨(u g).2.sub (u g₀).2, fun φ => ?_⟩)
      fun g _ g' _ e => Subtype.ext (by rw [← hu', ← hu', sub_left_injective e])
    rw [← InfinitePlace.apply, ← normAtPlace_apply, map_sub, hu', hu',
      show g.1 - g₀.1 = (g +ᵥ x) + -(g₀ +ᵥ x) by change _ = (g.1 + x) + -(g₀.1 + x); abel]
    have := normAtPlace_add_le (InfinitePlace.mk φ) (g +ᵥ x) (-(g₀ +ᵥ x))
    rw [normAtPlace_neg] at this
    linarith [w905124 _ hg (InfinitePlace.mk φ), w905124 _ h₀ (InfinitePlace.mk φ)]
  rw [convexBodyLT_volume, volume_fundamentalDomain_latticeBasis, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq] at key
  have w475049 : ((b ^ Module.finrank ℚ K : ℝ≥0) : ℝ≥0∞) ≤ (fin.toFinset.card * NNReal.sqrt ‖discr K‖₊ : ℝ≥0) := by
    refine (le_mul_of_one_le_left' (by exact_mod_cast one_le_convexBodyLTFactor K)).trans (key.trans ?_)
    push_cast
    exact mul_le_mul_right (mul_le_of_le_one_left' (pow_le_one' (by simp) _)) _
  have w303567 := NNReal.coe_le_coe.2 (ENNReal.coe_le_coe.1 w475049)
  simpa [Int.norm_eq_abs] using w303567

theorem v537254 {m q : ℕ} {ι : Type} [Fintype ι] (A : Fin m → ι → K) {H : ℝ}
    (hA : ∀ i, Height.logHeight (A i) ≤ H * Module.finrank ℚ K) (H0 : 0 ≤ H) (q0 : 0 < q) (J : Finset ι)
    (w513829 : (q + 1) * m < J.card) : ∃ x : ι → K, x ≠ 0 ∧ (∀ j ∉ J, x j = 0) ∧ (∀ i, A i ⬝ᵥ x = 0) ∧ ∀ j, IsIntegral ℤ (x j) ∧
      ∀ φ : K →+* ℂ, ‖φ (x j)‖ ≤ 140 * Fintype.card ι * Real.exp (Real.log |(discr K : ℝ)| / Module.finrank ℚ K + H / q) := by
  classical
  have d0 : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.2 Module.finrank_pos
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = Real.exp (Real.log |(discr K : ℝ)| / Module.finrank ℚ K / 2) := ⟨_, rfl⟩
  have w288486 : 1 ≤ ρ := hρ ▸ Real.one_le_exp (by have := Real.log_nonneg D1; positivity)
  have w041300 : ρ ^ Module.finrank ℚ K = √|(discr K : ℝ)| := by
    rw [hρ, ← Real.exp_nat_mul, ← Real.exp_log (Real.sqrt_pos.2 (one_pos.trans_le D1)), Real.log_sqrt (abs_nonneg _)]
    congr 1; field_simp
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card ι := ⟨_, rfl⟩
  have n1 : 1 ≤ n := by rw [hn]; exact_mod_cast (show 1 ≤ J.card by omega).trans (Finset.card_le_univ J)
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (H / q) := ⟨_, rfl⟩
  have w926895 : 1 ≤ E := hE ▸ Real.one_le_exp (by positivity)
  have Eq : E ^ q = Real.exp H := by rw [hE, ← Real.exp_nat_mul]; congr 1; field_simp
  have w778853 := Real.one_le_exp H0
  have w223984 : 1 ≤ n * ρ := one_le_mul_of_one_le_of_one_le n1 w288486
  obtain ⟨β, hβ⟩ : ∃ β, β = 35 * (n * ρ) * E := ⟨_, rfl⟩
  have w704652 : 1 < β := by nlinarith
  obtain ⟨S, hS, cS⟩ := v655071 (K := K) ⟨ρ * β, by positivity⟩
  change ∀ x ∈ S, IsIntegral ℤ x ∧ ∀ φ : K →+* ℂ, ‖φ x‖ ≤ 2 * (ρ * β) at hS
  change (ρ * β) ^ _ ≤ _ at cS
  rw [mul_pow, w041300, mul_comm, mul_le_mul_iff_left₀ (Real.sqrt_pos.2 (one_pos.trans_le D1))] at cS
  obtain ⟨Y, hY⟩ : ∃ Y, Y = n * ρ * β * Real.exp H := ⟨_, rfl⟩
  have w590009 : 1 ≤ Y := hY ▸ one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le w223984 w704652.le) w778853
  let t : (ι → K) → Fin m × (K →+* ℂ) → ℝ := fun x p =>
    4 * Real.exp H * (((p.2 (A p.1 ⬝ᵥ x)).re + (p.2 (A p.1 ⬝ᵥ x)).im) / ⨆ j, ‖p.2 (A p.1 j)‖)
  have M0 : ∀ (φ : K →+* ℂ) i, 0 ≤ ⨆ j, ‖φ (A i j)‖ := fun φ i => Real.iSup_nonneg fun _ => norm_nonneg _
  have w236842 : ∀ (x : ι → K) (B : ℝ) (φ : K →+* ℂ) i, (∀ j, ‖φ (x j)‖ ≤ B) → ‖φ (A i ⬝ᵥ x)‖ ≤ n * B * ⨆ j, ‖φ (A i j)‖ :=
    fun x B φ i h => by
      rw [dotProduct, map_sum, hn, mul_assoc, ← nsmul_eq_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_)
      rw [map_mul, norm_mul, mul_comm]
      exact mul_le_mul (h j) (Finite.le_ciSup (fun j => ‖φ (A i j)‖) j) (norm_nonneg _) ((norm_nonneg _).trans (h j))
  have mem : ∀ x ∈ Fintype.piFinset fun j => if j ∈ J then S else {0}, (∀ j ∉ J, x j = 0) ∧
      ∀ j, IsIntegral ℤ (x j) ∧ ∀ φ : K →+* ℂ, ‖φ (x j)‖ ≤ 2 * (ρ * β) := fun x hx => by
    have z : ∀ j ∉ J, x j = 0 := fun j hj => by simpa [hj] using Fintype.mem_piFinset.1 hx j
    refine ⟨z, fun j => ?_⟩
    by_cases hj : j ∈ J
    · exact hS _ (by simpa [hj] using Fintype.mem_piFinset.1 hx j)
    · rw [z j hj]; exact ⟨isIntegral_zero, fun φ => by rw [map_zero, norm_zero]; positivity⟩
  obtain ⟨x, hx, x', hx', ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Fintype.piFinset fun j => if j ∈ J then S else {0})
    (t := Fintype.piFinset fun _ : Fin m × (K →+* ℂ) => Finset.Icc (-(⌈16 * Y⌉₊ : ℤ)) ⌈16 * Y⌉₊) (by
      rw [Fintype.card_piFinset, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Embeddings.card, show ((⌈16 * Y⌉₊ : ℤ) + 1 - -⌈16 * Y⌉₊).toNat = 2 * ⌈16 * Y⌉₊ + 1 by omega]
      simp only [apply_ite Finset.card, Finset.card_singleton, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
      have c1 : ((2 * ⌈16 * Y⌉₊ + 1 : ℕ) : ℝ) ≤ β ^ (q + 1) := by
        have := Nat.ceil_lt_add_one (show 0 ≤ 16 * Y by positivity)
        have c : 35 * (n * ρ) * Real.exp H ≤ β ^ q := by
          rw [hβ, mul_pow, Eq]
          exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) q0.ne') (by positivity)
        have := mul_le_mul_of_nonneg_right c (show 0 ≤ β by positivity)
        push_cast
        rw [pow_succ]
        nlinarith
      rw [← Nat.cast_lt (α := ℝ), Nat.cast_pow, Nat.cast_pow]
      refine ((pow_le_pow_left₀ (Nat.cast_nonneg _) c1 _).trans_lt ?_).trans_le (pow_le_pow_left₀ (by positivity) cS _)
      rw [← pow_mul, ← pow_mul, ← mul_assoc, mul_comm _ J.card]
      exact pow_lt_pow_right₀ w704652 (Nat.mul_lt_mul_of_pos_right w513829 Module.finrank_pos))
    (f := fun x p => ⌊t x p⌋) fun x hx => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun p => by
      have b := w236842 x _ p.2 p.1 fun j => ((mem x hx).2 j).2 p.2
      have c : |t x p| ≤ 16 * Y := by
        simp only [t]
        rw [abs_mul, abs_of_pos (by positivity), abs_div, abs_of_nonneg (M0 _ _), hY,
          show 16 * (n * ρ * β * Real.exp H) = 4 * Real.exp H * (2 * (n * (2 * (ρ * β)))) by ring]
        refine mul_le_mul_of_nonneg_left (div_le_of_le_mul₀ (M0 _ _) (by positivity) ((abs_add_le _ _).trans ?_)) (by positivity)
        linarith [Complex.abs_re_le_norm (p.2 (A p.1 ⬝ᵥ x)), Complex.abs_im_le_norm (p.2 (A p.1 ⬝ᵥ x))]
      have c2 := Nat.le_ceil (16 * Y)
      rw [Finset.mem_Icc, Int.le_floor, Int.floor_le_iff]
      push_cast
      constructor <;> linarith [abs_le.1 c])
  have tt : ∀ p, |t (x - x') p| < 1 := fun p => by
    rw [show t (x - x') p = t x p - t x' p by simp only [t, dotProduct_sub, map_sub, Complex.sub_re, Complex.sub_im]; ring]
    exact Int.abs_sub_lt_one_of_floor_eq_floor (congrFun e p)
  have ii : ∀ j, IsIntegral ℤ ((x - x') j) := fun j => ((mem x hx).2 j).1.sub ((mem x' hx').2 j).1
  have nn : ∀ j (φ : K →+* ℂ), ‖φ ((x - x') j)‖ ≤ 4 * (ρ * β) := fun j φ => by
    rw [Pi.sub_apply, map_sub]
    linarith [norm_sub_le (φ (x j)) (φ (x' j)), ((mem x hx).2 j).2 φ, ((mem x' hx').2 j).2 φ]
  refine ⟨x - x', sub_ne_zero.2 ne, fun j hj => by rw [Pi.sub_apply, (mem x hx).1 j hj, (mem x' hx').1 j hj, sub_zero],
    fun i => v665726 (hA i) ii fun φ => ?_, fun j => ⟨ii j, fun φ => (nn j φ).trans (le_of_eq ?_)⟩⟩
  · rcases (M0 φ i).eq_or_lt with z | z
    · simpa [← z] using w236842 _ _ φ i fun j => nn j φ
    have a := tt (i, φ)
    have b := tt (i, ComplexEmbedding.conjugate φ)
    simp only [t, ComplexEmbedding.conjugate_coe_eq, Complex.conj_re, Complex.conj_im, Complex.norm_conj] at a b
    rw [← mul_div_assoc, abs_div, abs_of_pos z, div_lt_one z, abs_mul, abs_of_pos (by positivity)] at a b
    have c := Complex.norm_le_abs_re_add_abs_im (φ (A i ⬝ᵥ (x - x')))
    generalize (φ (A i ⬝ᵥ (x - x'))).re = u at a b c
    generalize (φ (A i ⬝ᵥ (x - x'))).im = v at a b c
    have c1 : |u| + |v| ≤ |u + v| + |u + -v| := by
      have := abs_add_le (u + v) (u + -v)
      have := abs_sub (u + v) (u + -v)
      rw [show u + v + (u + -v) = 2 * u by ring, show u + v - (u + -v) = 2 * v by ring, abs_mul, abs_two] at *
      linarith
    rw [Real.exp_neg, ← mul_div_assoc, le_div_iff₀ two_pos, le_mul_inv_iff₀ (Real.exp_pos H)]
    nlinarith [Real.exp_pos H]
  · rw [hβ, ← hn, Real.exp_add, ← hE, ← add_halves (_ / (Module.finrank ℚ K : ℝ)), Real.exp_add, ← hρ]; ring

theorem w508402 : w963937 := by
  classical
  refine ⟨6, fun K _ _ m n q A H hA H0 q0 => ?_⟩
  generalize hV : Submodule.span K (_ : Set (Fin n → K)) = V
  by_contra c
  obtain ⟨s, s1, -, s2, w624511⟩ := exists_linearIndepOn_extension (K := K) (v := fun j : Fin n => V.mkQ (Pi.single j 1))
    (linearIndepOn_empty K _) (Set.empty_subset Set.univ)
  have top : ⊤ ≤ Submodule.span K ((fun j : Fin n => V.mkQ (Pi.single j 1)) '' s) := fun y _ => by
    obtain ⟨y, rfl⟩ := V.mkQ_surjective y
    rw [pi_eq_sum_univ' y, map_sum]
    exact sum_mem fun j _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (s2 ⟨j, trivial, rfl⟩)
  have c1 := V.finrank_quotient_add_finrank
  have c2 : Module.finrank K ((Fin n → K) ⧸ V) ≤ s.toFinset.card := by
    rw [Set.toFinset_card]
    exact finrank_le_of_span_eq_top (v := fun j : s => V.mkQ (Pi.single j.1 1)) (top_le_iff.1 (top.trans_eq (congrArg _ (Set.image_eq_range _ _))))
  rw [Module.finrank_fin_fun] at c1
  obtain ⟨x, x0, x1, w838305, w862646⟩ := v537254 A hA H0 q0 s.toFinset (by omega)
  have xV : x ∈ V := hV ▸ Submodule.subset_span ⟨funext w838305, fun j => ⟨(w862646 j).1, ?_⟩⟩
  · refine x0 (funext fun j => ?_)
    by_cases hj : j ∈ s
    · refine linearIndepOn_iff'.1 w624511 s.toFinset x (by simp) ?_ j (by simpa using hj)
      rw [Finset.sum_subset (Finset.subset_univ _) fun j _ h => by rw [x1 j h, zero_smul]]
      simp only [← map_smul, ← map_sum]
      rw [← pi_eq_sum_univ' x]
      exact (Submodule.Quotient.mk_eq_zero V).2 xV
    · exact x1 j (by simpa using hj)
  have d1 : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have w702372 : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine (canonicalEmbedding.norm_le_iff _ _).2 fun φ => ((w862646 j).2 φ).trans (mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (by positivity)
    (by positivity))
  · rw [Fintype.card_fin, pow_succ]
    exact mul_le_mul ((show (140 : ℝ) ≤ 3 ^ 5 by norm_num).trans (pow_le_pow_left₀ (by norm_num) (by linarith) 5)) (by linarith) n0
      (by positivity)
  · have := div_nonneg w702372 (zero_le_one.trans d1)
    rw [mul_div_assoc]; push_cast; linarith

end w581521.E.w025729
