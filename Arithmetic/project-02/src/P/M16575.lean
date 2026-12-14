import P.M05499

noncomputable section

namespace w439130.w893729.w303889

open Module w902588 IntermediateField NumberField w848704 v010040 Polynomial
open w285463 (w588337 v624124 w486150 w338772)
open scoped Classical

namespace w082544

theorem w952183 (v : AbsoluteValue w687479 ℝ) (h : ∀ n : ℕ, v n ≤ 1) : IsNonarchimedean v := by
  have hU : IsUltrametricDist (WithAbs v) :=
    isUltrametricDist_iff_forall_norm_natCast_le_one.2 fun n => by
      rw [← map_natCast (WithAbs.equiv v).symm n, WithAbs.equiv_symm_apply,
        WithAbs.norm_toAbs_eq]
      exact h n
  intro x y
  have := IsUltrametricDist.norm_add_le_max (WithAbs.toAbs v x) (WithAbs.toAbs v y)
  simpa [← WithAbs.norm_toAbs_eq] using this

theorem w767896 (x y : ℝ) (h : x * y = 1) : -Real.log y = Real.log x := by
  have hx : x ≠ 0 := left_ne_zero_of_mul_eq_one h
  have hy : y ≠ 0 := right_ne_zero_of_mul_eq_one h
  have := Real.log_mul hx hy
  rw [h, Real.log_one] at this
  linarith

theorem w975957 {F E K : Type} [Field F] [Algebra F w687479] [Field E] [Algebra E w687479] [Field K]
    [Algebra w687479 K] {n : ℕ} (C : w209440 F K n) (hFE : w231743 F ≤ w231743 E) {φ : K} (h : C.v542217 F φ) :
    C.v542217 E φ := by
  intro γ hγ
  apply h γ
  intro a
  obtain ⟨c, hc⟩ := hFE (up a) ⟨a, rfl⟩
  rw [← hc, hγ c]

theorem w470550 {E : Type} [Field E] [NumberField E] (v : FinitePlace E) (m : ℕ) :
    v (m : E) ≤ 1 :=
  IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) (fun x y => v.add_le x y)

end w082544

theorem w082544 : w705264 := by
  intro hPL w204204 hIM w099240 w322993 w297803 N₀ N w r ε hε hN hw
  obtain ⟨w691908, w057948⟩ := w322993 N₀
  have w294697 : 0 < (r : ℝ) * max w691908 0 + 1 := by positivity
  set δ : ℝ := ε / (r * max w691908 0 + 1) with w930953
  have hδ : 0 < δ := div_pos hε w294697
  have w197401 : (r : ℝ) * δ * w691908 ≤ ε := by
    have h1 : (r : ℝ) * max w691908 0 / (r * max w691908 0 + 1) ≤ 1 := by
      rw [div_le_one w294697]; linarith
    have h2 : (r : ℝ) * δ * max w691908 0 = ε * ((r : ℝ) * max w691908 0 / (r * max w691908 0 + 1)) := by
      rw [w930953]; ring
    have h3 : (r : ℝ) * δ * w691908 ≤ (r : ℝ) * δ * max w691908 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    nlinarith
  obtain ⟨w056814, w106705⟩ := hIM N₀ N w δ hδ
  set A' : ℝ := max w056814 1 with hA'
  have w479880 : 1 ≤ A' := le_max_right _ _
  refine ⟨r * (N + 1) * Real.log N.factorial + r * Real.log (2 * A') + ε, ?_⟩
  intro F K _ _ _ _ _ _ n C X s b f hP hli w217862
  have hmem : ∀ j, f j ∈ X.R w 0 := fun j => w217862 ▸ Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨w970999, w081952⟩ := w297803 N₀ N w K X s b hP.branch hP.le hN hw r f hli hmem
  obtain ⟨w749787, hZ2⟩ := w099240 F K n C (Finset.univ.image f)
  refine ⟨w970999 ∪ w749787 ∪ Finset.univ.image b, ?_⟩
  intro E _ _ _ hFE w512847 T
  have hb : ∀ i, w231743 E (b i) := fun i => w512847 _ (by simp)
  choose b' hb' using hb
  obtain rfl : b = fun i => up (b' i) := funext fun i => (hb' i).symm
  obtain ⟨w540900, hγ⟩ := w081952 E (fun a ha => w512847 a (by simp [ha]))
  choose w331914 w528902 using hγ
  have w775088 := hZ2 E (fun a ha => w512847 a (by simp [ha]))
  have hs : s ≤ N₀ := by have := hP.le; omega
  have hinj : Function.Injective b' := fun i j h => hP.branch.inj (by simp only [h])
  obtain ⟨rr, w492462, w599816, hsum⟩ := w057948 E s hs b' hinj
  have w774704 : 0 ≤ ht fun i => up (b' i) :=
    (hPL.part.1 (Fin s) (Fin s) _ _ fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  have w650745 : ∀ v, 1 ≤ w492462 v / rr v := fun v => by
    have h0 := (w599816 v).2.1
    rw [le_div_iff₀ h0]; linarith [(w599816 v).1]
  have hX1 : ∀ v, 1 ≤ A' * (w492462 v / rr v) ^ δ := fun v => by
    have := Real.one_le_rpow (w650745 v) hδ.le
    nlinarith
  set M : InfinitePlace E → ℕ := fun v => ⌈A' * (w492462 v / rr v) ^ δ⌉₊ with w357003
  have hM1 : ∀ v, A' * (w492462 v / rr v) ^ δ ≤ M v := fun v => Nat.le_ceil _
  have hM2 : ∀ v, (M v : ℝ) ≤ 2 * A' * (w492462 v / rr v) ^ δ := fun v => by
    have := Nat.ceil_lt_add_one (show 0 ≤ A' * (w492462 v / rr v) ^ δ by linarith [hX1 v])
    have h' : (M v : ℝ) = (⌈A' * (w492462 v / rr v) ^ δ⌉₊ : ℝ) := rfl
    linarith [hX1 v]
  have w931902 : ∀ v, (0 : ℝ) < M v := fun v => by linarith [hX1 v, hM1 v]
  have w260099 : ∀ v, Real.log (M v) ≤ Real.log (2 * A') + δ * Real.log (w492462 v / rr v) :=
    fun v => by
    have h1 := Real.log_le_log (w931902 v) (hM2 v)
    have hp : 0 < w492462 v / rr v := by linarith [w650745 v]
    rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos hp _).ne', Real.log_rpow hp] at h1
    exact h1
  have w516159 : ∀ (c : E) (g : Matrix (Fin r) (Fin r) E) i,
      ∑ j, up ((c • g) i j) • f j = up c • ∑ j, up (g i j) • f j := by
    intro c g i
    simp [Matrix.smul_apply, smul_eq_mul, map_mul, mul_smul, Finset.smul_sum]
  have w905221 : ∀ (g : Matrix (Fin r) (Fin r) E) i, ∑ j, up (g i j) • f j ∈ X.R w 0 :=
    fun g i => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hmem j)
  have w761300 : ∀ v : InfinitePlace E,
      v (w331914 v.1).det * w860467 (T.inf v) X (fun i => up (b' i)) N w f = 1 :=
    fun v => (w528902 v.1 (T.inf v) (T.inf_eq v)).1
  have w556767 : ∀ v : FinitePlace E,
      v (w331914 v.1).det * w860467 (T.fin v) X (fun i => up (b' i)) N w f = 1 :=
    fun v => (w528902 v.1 (T.fin v) (T.w427449 v)).1
  have w068060 : ∀ (v : InfinitePlace E) (c : E) (g : Matrix (Fin r) (Fin r) E),
      v (c • g).det = v c ^ r * v g.det := by
    intro v c g; rw [Matrix.det_smul, Fintype.card_fin, map_mul, map_pow]
  have w821403 : ∀ (v : FinitePlace E) (c : E) (g : Matrix (Fin r) (Fin r) E),
      v (c • g).det = v c ^ r * v g.det := by
    intro v c g; rw [Matrix.det_smul, Fintype.card_fin, map_mul, map_pow]
  have w230514 : ∀ v : InfinitePlace E, v (((M v : ℚ)⁻¹ : ℚ) : E) = (M v : ℝ)⁻¹ :=
    fun v => by
    rw [Rat.cast_inv, Rat.cast_natCast, map_inv₀, ← v.norm_embedding_eq, map_natCast,
      Complex.norm_natCast]
  have w618006 : ((N.factorial : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)
  have w617967 : ∀ v : FinitePlace E, 0 < v ((N.factorial : ℕ) : E) := fun v =>
    FinitePlace.pos_iff.2 w618006
  obtain ⟨hsupp, w728137⟩ := (hPL.plain E).2.2.2.2 N.factorial (Nat.factorial_ne_zero N)
  set q : InfinitePlace E → ℚ := fun v => ((M v : ℚ))⁻¹ with w072005
  have w190203 : ∀ v, ((q v : ℚ) : E) ≠ 0 := fun v => by
    have : (M v : ℚ) ≠ 0 := by exact_mod_cast (w931902 v).ne'
    exact Rat.cast_ne_zero.2 (inv_ne_zero this)
  refine ⟨fun v => ((q v : ℚ) : E) • w331914 v.1,
    fun v => (((N.factorial : ℕ) : E) ^ (N + 1)) • w331914 v.1,
    ⟨fun j => w775088 (f j) (Finset.mem_image_of_mem f (Finset.mem_univ j)), ⟨hli, w217862⟩,
      ?_, ?_, ?_⟩, ?_⟩
  ·
    intro v
    refine ⟨?_, ?_⟩
    · rw [Matrix.det_smul]
      refine mul_ne_zero (pow_ne_zero _ (w190203 v)) fun h => ?_
      have := w761300 v
      rw [h, map_zero, zero_mul] at this
      exact zero_ne_one this
    · intro i σ hσ
      rw [w516159]
      have w974735 : up ((q v : ℚ) : E) = ((q v : ℚ) : w687479) := map_ratCast _ _
      rw [w974735]
      set v' : AbsoluteValue w687479 ℝ := (NormedField.toAbsoluteValue ℂ).comp σ.injective
        with w509176
      have hv' : ∀ a, v' a = ‖σ a‖ := fun a => by
        rw [w509176, AbsoluteValue.comp_apply, NormedField.toAbsoluteValue_apply]
      have w665265 : ∀ a : E, v' (up a) = v.1 a := fun a => by rw [hv']; exact hσ a
      obtain ⟨_, w462405⟩ := w528902 v.1 v' w665265
      have w990265 : (⇑v' : w687479 → ℝ) = fun a => ‖σ a‖ := funext hv'
      rw [w990265] at w462405
      refine w106705 K X s _ hP.branch hP.le hN hw σ (rr v) (w492462 v) _ (w905221 _ i) (w462405 i)
        ⟨(w599816 v).2.1, fun i j hij => ?_⟩ (q v) ?_
      · show rr v ≤ ‖σ (up (b' i) - up (b' j))‖ ∧
          ‖σ (up (b' i) - up (b' j))‖ ≤ w492462 v
        rw [← map_sub, hσ]; exact (w599816 v).2.2 i j hij
      · have hqr : ((q v : ℚ) : ℝ) = (M v : ℝ)⁻¹ := by simp [w072005]
        rw [hqr, abs_inv, Nat.abs_cast, inv_mul_le_iff₀ (w931902 v), mul_one]
        calc w056814 * (w492462 v / rr v) ^ δ ≤ A' * (w492462 v / rr v) ^ δ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _)
                (Real.rpow_nonneg (by linarith [w650745 v]) _)
          _ ≤ M v := hM1 v
  ·
    intro v
    refine ⟨?_, ?_⟩
    · rw [Matrix.det_smul]
      refine mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ w618006)) fun h => ?_
      have := w556767 v
      rw [h, map_zero, zero_mul] at this
      exact zero_ne_one this
    · intro i v' V w665265 hV
      obtain ⟨_, w462405⟩ := w528902 v.1 v' w665265
      have hna : IsNonarchimedean v' := w082544.w952183 v' fun m => by
        have := w665265 (m : E)
        rw [show up (m : E) = (m : w687479) from map_natCast _ _] at this
        rw [this]
        exact w082544.w470550 v m
      obtain ⟨i0, w802658⟩ :=
        w204204 N₀ N w K X s _ hP.branch hP.le hN hw v' hna _ (w905221 _ i) (w462405 i) V hV
      refine ⟨_, w802658, X.x - algebraMap w687479 K (up (b' i0)), ?_, ?_⟩
      · show C.v542217 E _
        intro γ hγ
        rw [map_sub, w082544.w975957 C hFE hP.rat γ hγ, C.w144029, hγ]
      · have hD : X.D (X.x - algebraMap w687479 K (up (b' i0))) = 1 := by
          rw [map_sub, X.hD, X.D.map_algebraMap, sub_zero]
        have hu : X.x - algebraMap w687479 K (up (b' i0)) ≠ 0 := fun h => by
          rw [h, map_zero] at hD
          exact zero_ne_one hD
        have hc : algebraMap w687479 K (up (((N.factorial : ℕ) : E) ^ (N + 1))) =
            ((N.factorial : ℕ) : K) ^ (N + 1) := by simp [up]
        beta_reduce
        rw [w516159, hD, Algebra.smul_def, hc, div_pow, one_pow, mul_one_div, mul_div_assoc,
          div_self (pow_ne_zero _ hu), mul_one]
  ·
    refine (hsupp.union (w540900 T)).subset fun v w573381 => ?_
    by_contra hc
    rw [Set.mem_union, not_or] at hc
    obtain ⟨h1, h2⟩ := hc
    have w860464 : Real.log (v ((N.factorial : ℕ) : E)) = 0 := by
      by_contra w713276; exact h1 w713276
    have h2' : w860467 (T.fin v) X (fun i => up (b' i)) N w f = 1 := by simpa using h2
    have w291770 := Real.eq_one_of_pos_of_log_eq_zero (w617967 v) w860464
    have h3 := w556767 v
    rw [h2', mul_one] at h3
    apply w573381
    show v ((((N.factorial : ℕ) : E) ^ (N + 1)) • w331914 v.1).det = 1
    rw [w821403, map_pow, w291770, h3]
    simp
  ·
    simp only [Ext.v333875, v010040.w907786]
    have w008990 : ∀ v : InfinitePlace E, v ((q v : ℚ) : E) = (M v : ℝ)⁻¹ := fun v => by
      rw [w072005]; exact w230514 v
    have hinf : ∀ v : InfinitePlace E,
        (v.mult : ℝ) * -Real.log (w860467 (T.inf v) X (fun i => up (b' i)) N w f)
          ≤ v.mult * Real.log (v ((((q v : ℚ) : E)) • w331914 v.1).det)
            + v.mult * r * (Real.log (2 * A') + δ * Real.log (w492462 v / rr v)) := by
      intro v
      have w579870 : v (w331914 v.1).det ≠ 0 := left_ne_zero_of_mul_eq_one (w761300 v)
      have w094685 : v ((q v : ℚ) : E) ^ r ≠ 0 := by
        rw [w008990]; exact pow_ne_zero _ (inv_ne_zero (w931902 v).ne')
      rw [w082544.w767896 _ _ (w761300 v), w068060, Real.log_mul w094685 w579870, Real.log_pow, w008990,
        Real.log_inv]
      have hm : (0 : ℝ) ≤ v.mult := Nat.cast_nonneg _
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left (w260099 v) (mul_nonneg hm hr)]
    have hI := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hinf v
    rw [Finset.sum_add_distrib] at hI
    have hm : ∑ v : InfinitePlace E, (v.mult : ℝ) = finrank ℚ E := by
      rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    have w354342 : ∑ v : InfinitePlace E,
        (v.mult : ℝ) * r * (Real.log (2 * A') + δ * Real.log (w492462 v / rr v))
        = r * Real.log (2 * A') * ∑ v : InfinitePlace E, (v.mult : ℝ)
          + r * δ * ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (w492462 v / rr v) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    have w494443 : ∀ v : FinitePlace E,
        Real.log (v ((((N.factorial : ℕ) : E) ^ (N + 1)) • w331914 v.1).det)
          = -Real.log (w860467 (T.fin v) X (fun i => up (b' i)) N w f)
            + (r * (N + 1)) * Real.log (v ((N.factorial : ℕ) : E)) := by
      intro v
      have w579870 : v (w331914 v.1).det ≠ 0 := left_ne_zero_of_mul_eq_one (w556767 v)
      rw [w821403, map_pow, ← pow_mul, Real.log_mul (pow_ne_zero _ (w617967 v).ne') w579870,
        Real.log_pow, w082544.w767896 _ _ (w556767 v)]
      push_cast; ring
    have ha : (Function.support fun v : FinitePlace E =>
        -Real.log (w860467 (T.fin v) X (fun i => up (b' i)) N w f)).Finite :=
      (w540900 T).subset fun v w573381 => by
        rw [Function.mem_support] at w573381
        simp only [Set.mem_ofPred_eq]
        intro h
        exact w573381 (by rw [h, Real.log_one, neg_zero])
    have hb2 : (Function.support fun v : FinitePlace E =>
        ((r : ℝ) * (N + 1)) * Real.log (v ((N.factorial : ℕ) : E))).Finite :=
      hsupp.subset fun v w573381 => by
        rw [Function.mem_support] at w573381 ⊢
        intro h
        exact w573381 (by rw [h, mul_zero])
    have hF :
        ∑ᶠ v : FinitePlace E, Real.log (v ((((N.factorial : ℕ) : E) ^ (N + 1)) • w331914 v.1).det)
        = ∑ᶠ v : FinitePlace E, -Real.log (w860467 (T.fin v) X (fun i => up (b' i)) N w f)
          - (r * (N + 1)) * (finrank ℚ E * Real.log (N.factorial : ℕ)) := by
      rw [finsum_congr w494443, finsum_add_distrib ha hb2, ← mul_finsum, w728137]
      ring
    have key : (r : ℝ) * δ * (finrank ℚ E * (w691908 * ((ht fun i => up (b' i)) + 1)))
        ≤ finrank ℚ E * (ε * ((ht fun i => up (b' i)) + 1)) := by
      have hd : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
      have e1 : (r : ℝ) * δ * w691908 * ((ht fun i => up (b' i)) + 1)
          ≤ ε * ((ht fun i => up (b' i)) + 1) :=
        mul_le_mul_of_nonneg_right w197401 (by linarith)
      calc _ = (finrank ℚ E : ℝ) * ((r : ℝ) * δ * w691908 * ((ht fun i => up (b' i)) + 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left e1 hd
    have hsum' := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ r * δ by positivity)
    rw [w354342, hm] at hI
    linarith [hI, hF, key, hsum']

end w439130.w893729.w303889
