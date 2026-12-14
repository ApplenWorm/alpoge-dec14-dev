import P.M86950
set_option autoImplicit false

namespace w858682.w466249
open NumberField Height w955610 E291425 Real
open Module (finrank)
theorem w938749 {E : Type} [Field E] [NumberField E] (w : FinitePlace E) {x y : E} (n : x ≠ 0) (h : w x < w y) :
    log (E291425.w225675 w) + log (w x) ≤ log (w y) := by
  have a : 0 < w x := FinitePlace.pos_iff.2 n
  have b := a.trans h
  have c := w179779 w (show w (x / y) < 1 by rwa [map_div₀, div_lt_one b])
  rw [map_div₀] at c
  have := log_le_log (div_pos a b) c
  rw [log_div a.ne' b.ne', log_inv] at this
  linarith
theorem w272836 : w634230 := by
  intro E ι ι' ι'' B κ _ _ _ _ _ _ _ γ s b j v e N C e0 hN hs h0 hi hf hb hc
  classical
  have := Fintype.ofFinite B
  have := Fintype.ofFinite κ
  have d0 := w901613.v778051 E
  have w575353 : (0 : ℝ) ≤ e := e.cast_nonneg
  by_cases ha : γ = 0
  · rw [ha, w901613.w214858, mul_zero]
    exact add_nonneg (w901613.w779849 _) (mul_nonneg w575353 (add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => w901613.w779849 _)
      (le_max_right _ _)) (by positivity)))
  have : Nonempty ι := let ⟨i, _⟩ := Function.ne_iff.1 ha; ⟨i⟩
  have w314287 : (N : E) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have le : ∀ {σ : Type} [Fintype σ] (w : E → ℝ) (x : σ → E) i, w (x i) ≤ ⨆ i, w (x i) := fun w x i =>
    le_ciSup (f := fun i => w (x i)) (Finite.bddAbove_range _) i
  have t0 : ∀ w : E → ℝ, w 1 = 1 → ∀ l, 0 ≤ log (⨆ i, w (![1, b l] i)) := fun w o l => log_nonneg (o.ge.trans (le w ![1, b l] 0))
  have key : ∀ w : FinitePlace E, ∃ β, e * log (⨆ i, w (γ i)) ≤ log (⨆ i, w (s i)) + e * (log (w (j β)) -
      if ∃ i, w (v β i) ≠ 1 then log (E291425.w225675 w) else 0) - (e + 1) * log (w N) + e * ∑ l, log (⨆ i, w (![1, b l] i)) := fun w => by
    have p : ∀ x, x ≠ 0 → 0 < w x := fun x => FinitePlace.pos_iff.2
    have pa := w373112 w p ha
    have pb := w373112 w p hs
    obtain ⟨i, m⟩ : ∃ i, w (γ i) = ⨆ i, w (γ i) := exists_eq_ciSup_of_finite
    obtain ⟨β, k, h1, h2⟩ := hf w i
    rw [← m] at pa ⊢
    have w271445 := p _ (h0 β).1
    have u := mul_le_mul_of_nonneg_left (le w s k) (pow_pos w271445 e).le
    have g1 := log_le_log (mul_pos (p _ w314287) (pow_pos pa e)) (h1.trans u)
    rw [log_mul (p _ w314287).ne' (pow_pos pa e).ne', log_mul (pow_pos w271445 e).ne' pb.ne', log_pow, log_pow] at g1
    have w900349 := mul_le_mul_of_nonneg_left (log_nonpos (p _ w314287).le (w094009 w N)) w575353
    have w582664 := mul_nonneg w575353 (Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => t0 w (map_one w) l)
    refine ⟨β, ?_⟩
    split_ifs with c
    swap
    · linarith
    by_cases c1 : w N = 1
    swap
    · have := mul_le_mul_of_nonneg_left (w938749 w w314287 (y := 1) (((w094009 w N).lt_of_ne c1).trans_eq (map_one w).symm)) w575353
      rw [map_one, log_one] at this
      linarith
    by_cases c2 : ∀ l, w (b l) ≤ 1
    · obtain ⟨ξ, x⟩ := hb w c2
      have q := ((h2 c1).resolve_left fun a => c.elim fun l n => n (a l)).trans_le u
      rw [x] at pb q ⊢
      rw [← mul_pow, ← map_mul] at q
      have := mul_le_mul_of_nonneg_left (w938749 w (FinitePlace.pos_iff.1 pa) (lt_of_pow_lt_pow_left₀ e (apply_nonneg w _) q)) w575353
      rw [map_mul, log_mul w271445.ne' ((pow_ne_zero_iff e0.ne').1 pb.ne')] at this
      rw [log_pow, c1, log_one]
      linarith
    · obtain ⟨l, n⟩ := not_forall.1 c2
      have a := w938749 w one_ne_zero (y := b l) ((map_one w).trans_lt (not_le.1 n))
      rw [map_one, log_one, add_zero] at a
      have := mul_le_mul_of_nonneg_left (a.trans ((log_le_log (one_pos.trans (not_le.1 n)) (le w ![1, b l] 1)).trans
        (Finset.single_le_sum (fun l _ => t0 w (map_one w) l) (Finset.mem_univ l)))) w575353
      linarith
  have inf : ∀ w : InfinitePlace E, ∃ β, e * (w.mult * log (⨆ i, w (γ i))) ≤ w.mult * log N + e * (w.mult * log (w (j β))) +
      w.mult * log (⨆ i, w (s i)) := fun w => by
    have p : ∀ x, x ≠ 0 → 0 < w x := fun x => InfinitePlace.pos_iff.2
    have pa := w373112 w p ha
    have pb := w373112 w p hs
    obtain ⟨i, m⟩ : ∃ i, w (γ i) = ⨆ i, w (γ i) := exists_eq_ciSup_of_finite
    obtain ⟨β, k, h⟩ := hi w i
    rw [← m] at pa ⊢
    have w271445 := p _ (h0 β).1
    have g := log_le_log (pow_pos pa e) (h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le w s k) (pow_pos w271445 e).le)
      N.cast_nonneg))
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) pb.ne', log_pow, log_pow] at g
    exact ⟨β, by linarith [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg w.mult)]⟩
  choose β hβ using key
  choose α hα using inf
  obtain ⟨fa, w986238⟩ := w074820 ha
  obtain ⟨fb, w779527⟩ := w074820 hs
  have w249014 := fun l => w074820 (x := ![1, b l]) fun z => one_ne_zero (congrFun z 0)
  have fj := Filter.eventually_cofinite.1 (w788113 j v h0)
  obtain ⟨S, hS⟩ := (((fa.union fb).union (fj.union (w694172 w314287))).union (Set.finite_iUnion fun l => (w249014 l).1)).exists_finset
  have w240417 := w243097 w314287
  have w626790 := hc α β
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inl (.inl h)))] at w986238
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inl (.inr h)))] at w779527
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inr (.inr fun e => h (by
    simp only [e, log_one]))))] at w240417
  rw [w473002, finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inr (.inl fun e => h (by
    simp [e]))))] at w626790
  replace w626790 : ∑ w : InfinitePlace E, w.mult * log (w (j (α w))) +
    ∑ w ∈ S, (log (w (j (β w))) - if ∃ i, w (v (β w) i) ≠ 1 then log (E291425.w225675 w) else 0) ≤ finrank ℚ E * C := by convert w626790
  have w382967 : ∑ w ∈ S, ∑ l, log (⨆ i, w (![1, b l] i)) ≤ ∑ l, logHeight ![1, b l] := Finset.sum_comm.trans_le (Finset.sum_le_sum fun l _ => by
    rw [(w249014 l).2, finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inr (Set.mem_iUnion.2 ⟨l, h⟩))]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (t0 w (map_one w) l)))
  have s1 := Finset.sum_le_sum (s := S) fun w _ => hβ w
  have s2 := Finset.sum_le_sum (s := Finset.univ) fun w _ => hα w
  have w624511 : ∑ w : InfinitePlace E, (w.mult : ℝ) = finrank ℚ E := by rw [← InfinitePlace.sum_mult_eq]; push_cast; rfl
  have w753680 : ∀ w : InfinitePlace E, w N = N := fun w => by rw [← w.norm_embedding_eq]; simp
  simp only [w753680] at w240417
  rw [← Finset.sum_mul, w624511, add_eq_zero_iff_neg_eq] at w240417
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← w240417] at s1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, w624511] at s2
  simp only [w901613.w168457]
  rw [← Finset.sum_div, ← mul_div_assoc, div_le_iff₀ d0, add_mul, mul_assoc, add_mul, add_mul, div_mul_cancel₀ _ d0.ne',
    div_mul_cancel₀ _ d0.ne', w986238, w779527]
  linarith [mul_le_mul_of_nonneg_left w626790 w575353, mul_le_mul_of_nonneg_left w382967 w575353,
    mul_le_mul_of_nonneg_left (le_max_left C 0) (mul_nonneg w575353 d0.le),
    mul_le_mul_of_nonneg_left (log_le_self N.cast_nonneg) (mul_nonneg (add_nonneg w575353 zero_le_two) d0.le),
    mul_le_mul_of_nonneg_right (Nat.one_le_cast.2 e0 : (1 : ℝ) ≤ e) (mul_nonneg d0.le N.cast_nonneg)]
end w858682.w466249
