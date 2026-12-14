import P.M96122
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem w828694 {n : ℕ} (f : Fin (n + 1) → ℝ) (hf : ∀ r, 0 < f r)
    (k : Fin (n + 1)) {a c : ℝ} (hc : 0 < c) (ha : f k ≤ c * a) :
    ((n : ℝ) + 1) * Real.log (f k) - ∑ r, Real.log (f r) - n * Real.log c ≤
      ∑ i : Fin n, Real.log (a / f (k.succAbove i)) := by
  have ha0 : 0 < a := pos_of_mul_pos_right ((hf k).trans_le ha) hc.le
  have w463900 : Real.log (f k) ≤ Real.log c + Real.log a := by
    rw [← Real.log_mul hc.ne' ha0.ne']
    exact Real.log_le_log (hf k) ha
  have hsplit : ∑ r, Real.log (f r) = Real.log (f k) + ∑ i : Fin n, Real.log (f (k.succAbove i)) :=
    Fin.sum_univ_succAbove _ k
  have w157548 : ∑ i : Fin n, Real.log (a / f (k.succAbove i)) =
      n * Real.log a - ∑ i : Fin n, Real.log (f (k.succAbove i)) := by
    rw [Finset.sum_congr rfl fun i _ => Real.log_div ha0.ne' (hf (k.succAbove i)).ne',
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [w157548, hsplit]
  nlinarith [mul_le_mul_of_nonneg_left w463900 hn]

omit [NumberField K] in
private theorem w925884 (n : ℕ) (k : Fin (n + 1)) :
    LinearIndependent K fun i => w865166 (K := K) n (k.succAbove i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨G, w654377, w391614⟩ : ∃ G : Fin (n + 1) → K, G k = 0 ∧ ∀ i, G (k.succAbove i) = g i :=
    ⟨Fin.insertNth k 0 g, Fin.insertNth_apply_same _ _ _, Fin.insertNth_apply_succAbove _ _ _⟩
  have hsum : ∑ r, G r • w865166 (K := K) n r = 0 := by
    rw [Fin.sum_univ_succAbove _ k, w654377, zero_smul, zero_add]
    simpa only [w391614] using hg
  have w721131 : ∀ j : Fin n, G 0 + G j.succ = 0 := by
    intro j
    have h := congrFun hsum j
    simpa [Finset.sum_apply, w865166, Fin.sum_univ_succ, Fin.succ_ne_zero, Fin.succ_inj] using h
  have h0 : G 0 = 0 := by
    by_cases hk : k = 0
    · exact hk ▸ w654377
    · obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.mpr hk
      have := w721131 s
      rw [w654377, add_zero] at this
      exact this
  have hG : ∀ r, G r = 0 := by
    intro r
    refine Fin.cases h0 (fun j => ?_) r
    have := w721131 j
    rw [h0, zero_add] at this
    exact this
  intro i
  rw [← w391614 i]
  exact hG _

omit [NumberField K] in
private theorem w071443 {n : ℕ} (x : Fin (n + 1) → K) (hx : ∑ i, x i = 0)
    (r : Fin (n + 1)) :
    w865166 n r ⬝ᵥ (fun j : Fin n => x j.succ) = if r = 0 then -x 0 else x r := by
  rw [Fin.sum_univ_succ] at hx
  refine Fin.cases ?_ (fun s => ?_) r
  · simp [dotProduct, w865166]
    linear_combination hx
  · simp [dotProduct, w865166, Fin.succ_ne_zero, Fin.succ_inj]

theorem w797762 : w108576 := by
  classical
  intro K _ _ n hn x hsum w867565
  have hx0 : ∀ r, x r ≠ 0 := by
    intro r
    have h := w867565 {r} (Finset.singleton_nonempty r) (by
      intro h
      have := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this
      omega)
    simpa using h
  have w303175 := w071443 x hsum
  have w704681 : ∀ (w : InfinitePlace K) r,
      w (w865166 n r ⬝ᵥ (fun j : Fin n => x j.succ)) = w (x r) := by
    intro w r
    rw [w303175 r]
    split_ifs with h
    · rw [h, InfinitePlace.coe_apply, InfinitePlace.coe_apply, AbsoluteValue.map_neg]
    · rfl
  have w599514 : ∀ (v : FinitePlace K) r,
      v (w865166 n r ⬝ᵥ (fun j : Fin n => x j.succ)) = v (x r) := by
    intro v r
    rw [w303175 r]
    split_ifs with h
    · rw [h, FinitePlace.coe_apply, FinitePlace.coe_apply, AbsoluteValue.map_neg]
    · rfl
  have w966496 : x 0 = -∑ j : Fin n, x j.succ := by
    rw [Fin.sum_univ_succ] at hsum
    linear_combination hsum
  have w143865 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have w678527 : ∀ w : InfinitePlace K, ∃ k, w (x k) = w467041 w x := fun w => exists_eq_ciSup_of_finite
  have w182318 : ∀ v : FinitePlace K, ∃ k, v (x k) = w369295 v x := fun v => exists_eq_ciSup_of_finite
  choose w182341 w678527 using w678527
  choose w507001 w182318 using w182318
  have w993928 : ∀ w : InfinitePlace K, 0 < w467041 w x := fun w => by
    rw [← w678527 w]; exact InfinitePlace.pos_iff.mpr (hx0 _)
  have w507661 : ∀ v : FinitePlace K, 0 < w369295 v x := fun v => by
    rw [← w182318 v]; exact FinitePlace.pos_iff.mpr (hx0 _)
  have w926984 : ∀ w : InfinitePlace K, w467041 w x ≤ n * w467041 w (fun j : Fin n => x j.succ) := by
    intro w
    have hy : ∀ j : Fin n, w (x j.succ) ≤ w467041 w (fun j : Fin n => x j.succ) := fun j =>
      le_ciSup (Finite.bddAbove_range (fun j : Fin n => w (x j.succ))) j
    have hy0 : 0 ≤ w467041 w (fun j : Fin n => x j.succ) :=
      (apply_nonneg w _).trans (hy ⟨0, by omega⟩)
    change (⨆ i, w (x i)) ≤ _
    refine ciSup_le fun r => ?_
    refine Fin.cases ?_ (fun s => ?_) r
    · change w (x 0) ≤ _
      rw [w966496, InfinitePlace.coe_apply, AbsoluteValue.map_neg]
      refine (AbsoluteValue.sum_le _ _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ => hy j).trans ?_
      simp
    · exact (hy s).trans (le_mul_of_one_le_left hy0 hn1)
  have w674138 : ∀ v : FinitePlace K, w369295 v x ≤ 1 * w369295 v (fun j : Fin n => x j.succ) := by
    intro v
    rw [one_mul]
    have hy : ∀ j : Fin n, v (x j.succ) ≤ w369295 v (fun j : Fin n => x j.succ) := fun j =>
      le_ciSup (Finite.bddAbove_range (fun j : Fin n => v (x j.succ))) j
    have hy0 : 0 ≤ w369295 v (fun j : Fin n => x j.succ) :=
      (apply_nonneg v _).trans (hy ⟨0, by omega⟩)
    change (⨆ i, v (x i)) ≤ _
    refine ciSup_le fun r => ?_
    refine Fin.cases ?_ (fun s => hy s) r
    change v (x 0) ≤ _
    rw [w966496, FinitePlace.coe_apply, AbsoluteValue.map_neg, ← FinitePlace.coe_apply]
    exact Finset.sum_induction _ (fun z => v z ≤ w369295 v (fun j : Fin n => x j.succ))
      (fun a b ha hb => (FinitePlace.add_le v a b).trans (max_le ha hb)) (by simpa using hy0)
      (fun j _ => hy j)
  have hU : (⋃ r, Function.mulSupport fun v : FinitePlace K => v (x r)).Finite :=
    Set.finite_iUnion fun r => FinitePlace.hasFiniteMulSupport (hx0 r)
  set U := hU.toFinset
  have w300138 : ∀ r, Function.mulSupport (fun v : FinitePlace K => v (x r)) ⊆ (U : Set (FinitePlace
      K)) :=
    fun r v w573381 => Finset.mem_coe.mpr (hU.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨r, w573381⟩))
  have w890177 : ∀ v, v ∉ U → ∀ r, v (x r) = 1 := by
    intro v w573381 r
    by_contra h
    exact w573381 (Finset.mem_coe.mp (w300138 r (Function.mem_mulSupport.mpr h)))
  set P : FinitePlace K → Prop := fun v => ∃ i j, v (x i) ≠ v (x j) with w799076
  have w683593 : ∀ v, ¬ P v → ∀ r, w369295 v x = v (x r) := by
    intro v w573381 r
    simp only [w799076, not_exists, not_not] at w573381
    unfold w369295
    rw [show (fun i => v (x i)) = fun _ => v (x r) from funext fun i => w573381 i r]
    exact ciSup_const
  have w654338 : ∀ v, P v → v ∈ U := by
    intro v w573381
    by_contra h
    obtain ⟨i, j, hij⟩ := w573381
    exact hij (by rw [w890177 v h i, w890177 v h j])
  set T := U.filter P with w954161
  refine ⟨T, fun w => (w182341 w).succAbove, fun v => (w507001 v).succAbove,
    And.intro (fun w => w925884 n _)
      (fun v _ => w925884 n _), ?_, ?_⟩
  ·
    unfold w285502 w655385
    congr 1
    rw [Real.log_prod fun v _ => Nat.cast_ne_zero.mpr
      (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot)]
    rw [finsum_eq_sum_of_support_subset (s := U), w954161, Finset.sum_filter]
    intro v w573381
    rw [Function.mem_support] at w573381
    refine Finset.mem_coe.mpr (w654338 v ?_)
    by_contra h
    exact w573381 (if_neg h)
  ·
    set d : ℝ := (Module.finrank ℚ K : ℝ) with hd
    have w579870 : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
    have w098827 : ∑ w : InfinitePlace K, (w.mult : ℝ) = d := by
      rw [hd]; exact_mod_cast InfinitePlace.sum_mult_eq
    have w493608 : Function.mulSupport (fun v : FinitePlace K => w369295 v x) ⊆ (U : Set (FinitePlace
        K)) := by
      intro v w573381
      by_contra h
      apply Function.mem_mulSupport.mp w573381
      have hP : ¬ P v := fun hp => h (Finset.mem_coe.mpr (w654338 v hp))
      rw [w683593 v hP 0, w890177 v (fun h' => h (Finset.mem_coe.mpr h')) 0]
    have w193674 : Real.log (w126728 x) = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w467041 w x) +
        ∑ v ∈ U, Real.log (w369295 v x) := by
      unfold w126728
      rw [finprod_eq_prod_of_mulSupport_subset _ w493608]
      rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ => (pow_pos (w993928 w) _).ne')
        (Finset.prod_ne_zero_iff.mpr fun v _ => (w507661 v).ne'),
        Real.log_prod fun w _ => (pow_pos (w993928 w) _).ne', Real.log_prod fun v _ => (w507661
            v).ne']
      simp only [Real.log_pow]
    have hpf : ∀ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) +
        ∑ v ∈ U, Real.log (v (x r)) = 0 := by
      intro r
      have h := prod_abs_eq_one (hx0 r)
      rw [finprod_eq_prod_of_mulSupport_subset _ (w300138 r)] at h
      have h' := congrArg Real.log h
      rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ =>
          (pow_pos (InfinitePlace.pos_iff.mpr (hx0 r)) _).ne')
        (Finset.prod_ne_zero_iff.mpr fun v _ => (FinitePlace.pos_iff.mpr (hx0 r)).ne'),
        Real.log_prod fun w _ => (pow_pos (InfinitePlace.pos_iff.mpr (hx0 r)) _).ne',
        Real.log_prod fun v _ => (FinitePlace.pos_iff.mpr (hx0 r)).ne'] at h'
      simpa only [Real.log_pow] using h'
    set e : ℝ := ∑ v ∈ U.filter (fun v => ¬ P v), Real.log (w369295 v x) with he
    have w259214 : ∑ v ∈ U, Real.log (w369295 v x) = ∑ v ∈ T, Real.log (w369295 v x) + e := by
      rw [he, w954161, Finset.sum_filter_add_sum_filter_not]
    have w869879 : ∀ r, ∑ v ∈ U, Real.log (v (x r)) = ∑ v ∈ T, Real.log (v (x r)) + e := by
      intro r
      rw [← Finset.sum_filter_add_sum_filter_not U P, he, ← w954161]
      congr 1
      exact Finset.sum_congr rfl fun v w573381 => by rw [w683593 v (Finset.mem_filter.mp w573381).2 r]
    have hA : ∀ w : InfinitePlace K, ((n : ℝ) + 1) * Real.log (w467041 w x) -
        ∑ r, Real.log (w (x r)) - n * Real.log n ≤
        ∑ i : Fin n, Real.log (w467041 w (fun j : Fin n => x j.succ) /
          w (w865166 n ((w182341 w).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      intro w
      simp only [w704681]
      rw [← w678527 w]
      exact w828694 (fun r => w (x r)) (fun r => InfinitePlace.pos_iff.mpr (hx0 r))
        (w182341 w) w143865 (by show w (x (w182341 w)) ≤ _; rw [w678527 w]; exact w926984 w)
    have hB : ∀ v : FinitePlace K, ((n : ℝ) + 1) * Real.log (w369295 v x) - ∑ r, Real.log (v (x r)) ≤
        ∑ i : Fin n, Real.log (w369295 v (fun j : Fin n => x j.succ) /
          v (w865166 n ((w507001 v).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      intro v
      simp only [w599514]
      rw [← w182318 v]
      have := w828694 (fun r => v (x r)) (fun r => FinitePlace.pos_iff.mpr (hx0 r))
        (w507001 v) one_pos (by show v (x (w507001 v)) ≤ _; rw [w182318 v]; exact w674138 v)
      simpa only [Real.log_one, mul_zero, sub_zero] using this
    have w666939 : ((n : ℝ) + 1) * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w467041 w x) -
        ∑ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) - d * (n * Real.log n) ≤
        ∑ w : InfinitePlace K, ∑ i : Fin n, (w.mult : ℝ) *
          Real.log (w467041 w (fun j : Fin n => x j.succ) /
            w (w865166 n ((w182341 w).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      have hle := Finset.sum_le_sum fun (w : InfinitePlace K) (_ : w ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hA w) (Nat.cast_nonneg (w.mult))
      refine le_of_eq_of_le ?_ (hle.trans_eq (Finset.sum_congr rfl fun w _ => by
          rw [Finset.mul_sum]))
      rw [← w098827, Finset.mul_sum, Finset.sum_comm, Finset.sum_mul, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.mul_sum]
      ring
    have w734527 : ((n : ℝ) + 1) * ∑ v ∈ T, Real.log (w369295 v x) - ∑ r, ∑ v ∈ T, Real.log (v (x r)) ≤
        ∑ v ∈ T, ∑ i : Fin n, Real.log (w369295 v (fun j : Fin n => x j.succ) /
          v (w865166 n ((w507001 v).succAbove i) ⬝ᵥ (fun j : Fin n => x j.succ))) := by
      refine le_of_eq_of_le ?_ (Finset.sum_le_sum fun v (_ : v ∈ T) => hB v)
      rw [Finset.mul_sum, Finset.sum_comm, ← Finset.sum_sub_distrib]
    have w056600 : ∑ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) +
        ∑ r, ∑ v ∈ T, Real.log (v (x r)) = -(((n : ℝ) + 1) * e) := by
      rw [← Finset.sum_add_distrib]
      have : ∀ r, ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (x r)) +
          ∑ v ∈ T, Real.log (v (x r)) = -e := fun r => by linarith [hpf r, w869879 r]
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    unfold w032363 v818239
    beta_reduce
    rw [← hd, le_div_iff₀ w579870]
    have hgoal : (((n : ℝ) + 1) * (Real.log (w126728 x) / d) - n * Real.log n) * d =
        ((n : ℝ) + 1) * Real.log (w126728 x) - d * (n * Real.log n) := by
      first | (field_simp; ring) | field_simp
    rw [hgoal, w193674, w259214]
    linarith [w666939, w734527, w056600]

end w403962.w560503
