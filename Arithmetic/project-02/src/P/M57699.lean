import P.M16617

noncomputable section

namespace w439130.w705092.v746865

open NumberField Height Module Polynomial

namespace w682430

lemma w573633 {K : Type} [Field K] [NumberField K] (w : FinitePlace K) (n : ℤ) :
    w (n : K) ≤ 1 := by
  have w573381 : IsNonarchimedean (w ·) := FinitePlace.add_le w
  exact w573381.apply_intCast_le_one (map_zero_le w 1) (map_one w) (map_neg_eq_map w)

lemma w678100 (m : ℤ) : 0 < w570589 m :=
  Finset.prod_pos fun _ hp => Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos

lemma w424427 {K : Type} [Field K] [CharZero K] (f : ℤ[X])
    (hs : (f.map (algebraMap ℤ K)).Splits) : ∃ α : Fin f.natDegree → K, w905247 f α := by
  have hinj : Function.Injective (algebraMap ℤ K) := RingHom.injective_int _
  have w795580 : (f.map (algebraMap ℤ K)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective hinj f
  obtain ⟨l, hl⟩ : ∃ l : List K, (l : Multiset K) = (f.map (algebraMap ℤ K)).roots :=
    ⟨_, Multiset.coe_toList _⟩
  have hlen : l.length = f.natDegree := by
    rw [← w795580, hs.natDegree_eq_card_roots, ← hl, Multiset.coe_card]
  refine ⟨fun i => l[(Fin.cast hlen.symm i : Fin l.length)], ?_⟩
  unfold w905247
  rw [← leadingCoeff_map_of_injective hinj]
  conv_lhs => rw [hs.eq_prod_roots]
  congr 1
  rw [← hl, Multiset.map_coe, Multiset.prod_coe, ← Fin.prod_univ_fun_getElem]
  exact Fintype.prod_equiv (finCongr hlen) _ _ (fun i => rfl)

lemma w799547 {K : Type} [Field K] {d : ℕ} (f : ℤ[X]) (α : Fin d → K)
    (hα : w905247 f α) (σ : K →+* ℂ) (z : ℂ) (hz : z ∈ f.rootSet ℂ) : ∃ i, σ (α i) = z := by
  rw [mem_rootSet'] at hz
  obtain ⟨w713276, w000881⟩ := hz
  have hf : f ≠ 0 := by rintro rfl; exact w713276 (Polynomial.map_zero _)
  have w428092 : f.map (algebraMap ℤ ℂ) = (f.map (algebraMap ℤ K)).map σ := by
    rw [Polynomial.map_map]; congr 1; exact RingHom.ext_int _ _
  rw [aeval_def, ← eval_map, w428092, hα, Polynomial.map_mul, map_C, Polynomial.map_prod,
    eval_mul, eval_C, eval_prod] at w000881
  rcases mul_eq_zero.mp w000881 with h | h
  · exfalso
    simp only [eq_intCast, map_intCast, Int.cast_eq_zero, leadingCoeff_eq_zero] at h
    exact hf h
  · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h
    refine ⟨i, ?_⟩
    simp only [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at hi
    exact (sub_eq_zero.mp hi).symm

lemma bound {E : Type} [Field E] [NumberField E] (w350140 : w056826) (w341614 : w920195)
    (ε w858269 : ℝ) (hε : 0 < ε) (f : ℤ[X]) (N : ℕ) (q : ℚ)
    (w157548 : ∀ (w268104 : ℚ[X]) (α : Fin f.natDegree → E), Function.Injective α →
      w268104.map (algebraMap ℚ E) = ∏ i, (X - C (α i)) →
        w266979 α / finrank ℚ E ≤
          (1 + ε) * (w563039 {w | ¬ w966096 w268104 w} + Real.log |(NumberField.discr ℚ : ℝ)|) + w858269)
    (hD : f.discr ≠ 0) (hN : 0 < N) (hq : q ≠ 0)
    (hw : ∀ (α : Fin f.natDegree → E) (w : FinitePlace E), w905247 f α →
      w (q : E) ≤ v225305 w.1 α ^ N)
    (hs : (f.map (algebraMap ℤ E)).Splits) (w617143 w020316 : ℂ) (w922698 : w617143 ∈ f.rootSet ℂ)
    (hz2 : w020316 ∈ f.rootSet ℂ) :
    ‖w617143 - w020316‖ ≤ Real.exp w858269 * w570589 (f.leadingCoeff * f.discr) ^ (1 + ε) * |(q : ℝ)| ^ (N : ℝ)⁻¹ := by
  have w062432 := w678100 (f.leadingCoeff * f.discr)
  rcases eq_or_lt_of_le (norm_nonneg (w617143 - w020316)) with h0 | hcpos
  · rw [← h0]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos w062432 _).le)
      (Real.rpow_nonneg (abs_nonneg _) _)
  have w029106 : f ≠ 0 := by
    rintro rfl; exact (mem_rootSet'.mp w922698).1 (Polynomial.map_zero _)
  have w671926 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr w029106
  have w459613 : (algebraMap ℚ E).comp (algebraMap ℤ ℚ) = algebraMap ℤ E := RingHom.ext_int _ _
  obtain ⟨α, hα⟩ := w424427 f hs
  have w860654 : Function.Injective (algebraMap ℤ E) := RingHom.injective_int _
  have w998236 : Function.Injective (algebraMap ℚ E) := (algebraMap ℚ E).injective
  obtain ⟨-, w758293⟩ := w350140 ℤ E f f.natDegree α w029106 hα
  set P := ∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2 with w799076
  have hP : P ≠ 0 := by
    intro h
    rw [h, mul_zero, map_eq_zero_iff _ w860654] at w758293
    exact hD w758293
  have hinj : Function.Injective α := by
    intro i j hij
    by_contra w713276
    apply hP
    rcases lt_or_gt_of_ne w713276 with h | h
    · exact Finset.prod_eq_zero (Finset.mem_univ i)
        (Finset.prod_eq_zero (Finset.mem_Ioi.mpr h) (by simp [hij]))
    · exact Finset.prod_eq_zero (Finset.mem_univ j)
        (Finset.prod_eq_zero (Finset.mem_Ioi.mpr h) (by simp [hij]))
  set w268104 : ℚ[X] := C ((f.leadingCoeff : ℚ)⁻¹) * f.map (algebraMap ℤ ℚ) with w195845
  have w606310 : w268104.map (algebraMap ℚ E) = ∏ i, (X - C (α i)) := by
    have h1 : algebraMap ℚ E ((f.leadingCoeff : ℚ)⁻¹) * algebraMap ℤ E f.leadingCoeff = 1 := by
      simp [w671926]
    rw [w195845, Polynomial.map_mul, map_C, Polynomial.map_map, w459613, hα, ← mul_assoc, ← C_mul,
      h1, C_1, one_mul]
  have hmonic : w268104.Monic := by
    rw [Monic.def, w195845, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_map_of_injective (RingHom.injective_int _)]
    simp [w671926]
  have w399000 : w905247 w268104 α := by
    rw [w905247, hmonic.leadingCoeff, map_one, C_1, one_mul, w606310]
  obtain ⟨-, hQP⟩ := w350140 ℚ E w268104 f.natDegree α hmonic.ne_zero w399000
  rw [hmonic.leadingCoeff, map_one, one_pow, one_mul] at hQP
  have w064947 : w268104.discr * (f.leadingCoeff : ℚ) ^ (2 * f.natDegree - 2) = (f.discr : ℚ) := by
    apply w998236
    rw [map_mul, hQP, map_pow, mul_comm]
    simpa using w758293.symm
  have hAD : f.leadingCoeff * f.discr ≠ 0 := mul_ne_zero w671926 hD
  obtain ⟨hTfin, w555678⟩ := w341614.2.2.2 _ hAD
  have hsub : {w : FinitePlace ℚ | ¬ w966096 w268104 w} ⊆
      {w : FinitePlace ℚ | w ((f.leadingCoeff * f.discr : ℤ) : ℚ) < 1} := by
    intro w hw'
    simp only [Set.mem_ofPred_eq] at hw' ⊢
    by_contra hlt
    apply hw'
    have h1 : w ((f.leadingCoeff * f.discr : ℤ) : ℚ) = 1 :=
      le_antisymm (w573633 w _) (not_lt.mp hlt)
    rw [Int.cast_mul, map_mul] at h1
    have ha := w573633 w f.leadingCoeff
    have hb := w573633 w f.discr
    have ha0 : 0 ≤ w (f.leadingCoeff : ℚ) := by positivity
    have w055743 : 0 ≤ w (f.discr : ℚ) := by positivity
    have hA1 : w (f.leadingCoeff : ℚ) = 1 := le_antisymm ha (by nlinarith)
    have hD1 : w (f.discr : ℚ) = 1 := le_antisymm hb (by nlinarith)
    refine ⟨1, 0, 1, w268104, one_ne_zero, by simp, hmonic, fun i => ?_, ?_⟩
    · rw [w195845, coeff_C_mul, coeff_map, map_mul, map_inv₀, hA1, inv_one, one_mul]
      simpa using w573633 w (f.coeff i)
    · have h2 := congrArg w w064947
      rw [map_mul, map_pow, hA1, one_pow, mul_one, hD1] at h2
      exact h2
  have w373821 : w563039 {w : FinitePlace ℚ | ¬ w966096 w268104 w} ≤
      Real.log (w570589 (f.leadingCoeff * f.discr)) := by
    rw [← w555678]
    exact (w341614.1 ℚ _ _).2 hTfin hsub
  have w646765 := w157548 w268104 α hinj w606310
  rw [NumberField.discr_rat] at w646765
  simp only [Int.cast_one, abs_one, Real.log_one, add_zero] at w646765
  have w700731 : w266979 α / finrank ℚ E ≤
      (1 + ε) * Real.log (w570589 (f.leadingCoeff * f.discr)) + w858269 := by
    have : (1 + ε) * w563039 {w : FinitePlace ℚ | ¬ w966096 w268104 w} ≤
        (1 + ε) * Real.log (w570589 (f.leadingCoeff * f.discr)) :=
      mul_le_mul_of_nonneg_left w373821 (by linarith)
    linarith
  let x : Fin f.natDegree × Fin f.natDegree → E := fun p => α p.1 - α p.2
  have hdiff : w266979 α = Real.log (mulHeight x) := rfl
  have w225198 : ∀ v : InfinitePlace E, ∃ p, v (x p) = ‖w617143 - w020316‖ := by
    intro v
    obtain ⟨i, hi⟩ := w799547 f α hα v.embedding w617143 w922698
    obtain ⟨j, hj⟩ := w799547 f α hα v.embedding w020316 hz2
    refine ⟨(i, j), ?_⟩
    rw [← InfinitePlace.norm_embedding_eq, map_sub, hi, hj]
  have hqv : ∀ v : InfinitePlace E, v (q : E) = |(q : ℝ)| := by
    intro v
    rw [← InfinitePlace.norm_embedding_eq, map_ratCast, Complex.norm_ratCast]
  obtain ⟨v0⟩ := (inferInstance : Nonempty (InfinitePlace E))
  have hx : x ≠ 0 := by
    obtain ⟨p, hp⟩ := w225198 v0
    intro h
    rw [h] at hp
    simp only [Pi.zero_apply, map_zero] at hp
    linarith
  have w880555 : (q : E) ≠ 0 := Rat.cast_ne_zero.mpr hq
  have hy : (q : E)⁻¹ • x ^ N ≠ 0 := by
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hx
    intro h
    have := congrFun h p
    simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero,
      inv_eq_zero, w880555, false_or] at this
    exact hp (pow_eq_zero_iff hN.ne' |>.mp this)
  have w471291 : mulHeight x ^ N = mulHeight ((q : E)⁻¹ • x ^ N) := by
    rw [mulHeight_smul_eq_mulHeight _ (inv_ne_zero w880555), mulHeight_pow]
  rw [NumberField.mulHeight_eq hy] at w471291
  obtain ⟨p0, -⟩ := Function.ne_iff.mp hx
  have : Nonempty (Fin f.natDegree × Fin f.natDegree) := ⟨p0⟩
  have hfin : 1 ≤ ∏ᶠ w : FinitePlace E, ⨆ p, w (((q : E)⁻¹ • x ^ N) p) := by
    refine one_le_finprod fun w => ?_
    have hwq := hw α w hα
    obtain ⟨p, hp⟩ := exists_eq_ciSup_of_finite (f := fun p => w (x p))
    have w826143 : v225305 w.1 α = w (x p) := hp.symm
    rw [w826143] at hwq
    have w207256 : 0 < w (q : E) := w.1.pos w880555
    refine le_trans ?_ (le_ciSup (Finite.bddAbove_range _) p)
    rw [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, map_mul, map_inv₀, map_pow,
      le_inv_mul_iff₀ w207256, mul_one]
    exact hwq
  have w075085 : (‖w617143 - w020316‖ ^ N / |(q : ℝ)|) ^ finrank ℚ E ≤
      ∏ v : InfinitePlace E, (⨆ p, v (((q : E)⁻¹ • x ^ N) p)) ^ v.mult := by
    rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun v _ => by positivity) (fun v _ => ?_)
    refine pow_le_pow_left₀ (by positivity) ?_ _
    obtain ⟨p, hp⟩ := w225198 v
    refine le_trans (le_of_eq ?_) (le_ciSup (Finite.bddAbove_range _) p)
    rw [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, map_mul, map_inv₀, map_pow, hp, hqv]
    ring
  have w137697 : (‖w617143 - w020316‖ ^ N / |(q : ℝ)|) ^ finrank ℚ E ≤ mulHeight x ^ N := by
    rw [w471291]
    refine w075085.trans (le_mul_of_one_le_right ?_ hfin)
    exact Finset.prod_nonneg fun v _ => pow_nonneg (Real.iSup_nonneg fun p => by positivity) _
  have hn : (0 : ℝ) < finrank ℚ E := Nat.cast_pos.mpr finrank_pos
  have w271105 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have w480655 : 0 < |(q : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr hq)
  have hH := mulHeight_pos x
  have w463900 := Real.log_le_log (by positivity) w137697
  rw [Real.log_pow, Real.log_pow, Real.log_div (by positivity) w480655.ne', Real.log_pow] at w463900
  rw [hdiff, div_le_iff₀ hn] at w700731
  set L := Real.log (w570589 (f.leadingCoeff * f.discr)) with hL
  set K := (1 + ε) * L + w858269 with hK
  have h1 : (finrank ℚ E : ℝ) * (N * Real.log ‖w617143 - w020316‖ - Real.log |(q : ℝ)|) ≤
      finrank ℚ E * (N * K) := by nlinarith
  have h2 := le_of_mul_le_mul_left h1 hn
  have h3 : (N : ℝ) * Real.log ‖w617143 - w020316‖ ≤ N * (K + Real.log |(q : ℝ)| * (N : ℝ)⁻¹) := by
    rw [mul_add, mul_comm (N : ℝ) (_ * _), mul_assoc, inv_mul_cancel₀ w271105.ne', mul_one]
    linarith
  have key := le_of_mul_le_mul_left h3 w271105
  rw [Real.rpow_def_of_pos w062432, Real.rpow_def_of_pos w480655, ← Real.exp_add, ← Real.exp_add]
  calc ‖w617143 - w020316‖ = Real.exp (Real.log ‖w617143 - w020316‖) := (Real.exp_log hcpos).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by rw [← hL]; linarith)

end w682430


theorem w682430 : w798573 := by
  intro w350140 w341614 w157548 d ε hε
  obtain ⟨w858269, hB0⟩ := w157548 d 1 ε hε
  refine ⟨Real.exp w858269, (Real.exp_pos _).le, ?_⟩
  intro f N q hd hD hN hq hw w617143 w922698 w020316 hz2
  subst hd
  let E := SplittingField (f.map (algebraMap ℤ ℚ))
  have : NumberField E := {}
  have hs : (f.map (algebraMap ℤ E)).Splits := by
    rw [show algebraMap ℤ E = (algebraMap ℚ E).comp (algebraMap ℤ ℚ) from RingHom.ext_int _ _,
      ← Polynomial.map_map]
    exact SplittingField.splits _
  exact w682430.bound w350140 w341614 ε w858269 hε f N q
    (fun w268104 α => hB0 ℚ E (by simp) w268104 α) hD hN hq (hw E) hs w617143 w020316 w922698 hz2

end w439130.w705092.v746865
