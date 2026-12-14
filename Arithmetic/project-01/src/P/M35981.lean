import P.M62711
set_option autoImplicit false

noncomputable section
open Filter Topology
theorem w249175.P.w333723.v537254 {T : Type} [AddCommGroup T] (h : T → ℝ) (C : ℝ) (hh : ∀ a b, |h (a + b) + h (a - b) - 2 * h a - h b - h (-b)| ≤ C) :
    ∃ q : T → ℝ, (∀ a, Tendsto (fun n : ℕ => h (n • a) / n ^ 2) atTop (𝓝 (q a))) ∧ (∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b) ∧ ∀ a, |h a + h (-a) - 2 * q a| ≤ C := by
  obtain ⟨s, hs⟩ : ∃ s : T → ℝ, ∀ a, s a = h a + h (-a) := ⟨_, fun _ => rfl⟩
  obtain ⟨o, ho⟩ : ∃ o : T → ℝ, ∀ a, o a = h a - h (-a) := ⟨_, fun _ => rfl⟩
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hh 0 0)
  have hn : ∀ a b, |h (-(a + b)) + h (-(a - b)) - 2 * h (-a) - h (-b) - h b| ≤ C := fun a b => by
    have := hh (-a) (-b)
    rwa [neg_neg, ← neg_add, ← neg_sub'] at this
  have s1 : ∀ a b, |s (a + b) + s (a - b) - 2 * s a - 2 * s b| ≤ 2 * C := fun a b => by
    have a1 := abs_le.1 (hh a b)
    have a2 := abs_le.1 (hn a b)
    simp only [hs]
    exact abs_le.2 ⟨by linarith [a1.1, a2.1], by linarith [a1.2, a2.2]⟩
  have s2 : ∀ a, |s (a + a) - 4 * s a| ≤ 3 * C := fun a => by
    have a1 := abs_le.1 (s1 a a)
    have a2 := abs_le.1 (s1 0 0)
    rw [sub_self] at a1 a2
    rw [add_zero] at a2
    exact abs_le.2 ⟨by linarith [a1.1, a2.1], by linarith [a1.2, a2.2]⟩
  have w802905 : ∀ a b, |o (a + b) - o a - o b| ≤ 2 * C := fun a b => by
    have a1 := abs_le.1 (hh a b)
    have a2 := abs_le.1 (hn a b)
    have a3 := abs_le.1 (hh b a)
    have w560602 := abs_le.1 (hn b a)
    rw [neg_sub] at a2 w560602
    rw [add_comm b a] at a3 w560602
    simp only [ho]
    exact abs_le.2 ⟨by linarith [a1.1, a2.2, a3.1, w560602.2], by linarith [a1.2, a2.1, a3.2, w560602.1]⟩
  have w538570 : ∀ a (n : ℕ), |o (n • a)| ≤ n * (|o a| + 2 * C) := fun a n => by
    induction n with
    | zero => simp [ho]
    | succ n ih =>
      have a1 := abs_le.1 (w802905 (n • a) a)
      have a2 := abs_le.1 ih
      rw [succ_nsmul]
      push_cast
      exact abs_le.2 ⟨by linarith [a1.1, a2.1, neg_abs_le (o a)], by linarith [a1.2, a2.2, le_abs_self (o a)]⟩
  let f : T → ℕ → ℝ := fun a n => s (2 ^ n • a) * (1 / 4) ^ n
  have fd : ∀ a n, dist (f a n) (f a (n + 1)) ≤ 3 * C / 4 * (1 / 4) ^ n := fun a n => by
    have e : f a n - f a (n + 1) = -((s (2 ^ n • a + 2 ^ n • a) - 4 * s (2 ^ n • a)) / 4 * (1 / 4) ^ n) := by
      simp only [f]
      rw [pow_succ 2, mul_two, add_nsmul, pow_succ]; ring
    rw [Real.dist_eq, e, abs_neg, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 / 4) ^ n), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    gcongr
    exact s2 _
  choose Q hQ using fun a => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 4) _ (by norm_num) (fd a))
  have w087246 : ∀ a, |s a - Q a| ≤ C := fun a => by
    have := dist_le_of_le_geometric_of_tendsto₀ (1 / 4) _ (by norm_num) (fd a) (hQ a)
    simp only [f, pow_zero, one_smul, mul_one, Real.dist_eq] at this
    exact this.trans_eq (by ring)
  have w105579 : ∀ a b, Q (a + b) + Q (a - b) = 2 * Q a + 2 * Q b := fun a b => by
    have t1 := ((((hQ (a + b)).add (hQ (a - b))).sub ((hQ a).const_mul 2)).sub ((hQ b).const_mul 2)).abs
    have t2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).const_mul (2 * C)
    have := le_of_tendsto_of_tendsto' t1 t2 fun n => by
      have e : f (a + b) n + f (a - b) n - 2 * f a n - 2 * f b n = (s (2 ^ n • a + 2 ^ n • b) + s (2 ^ n • a - 2 ^ n • b) - 2 * s (2 ^ n • a) - 2 * s (2 ^ n • b)) * (1 / 4) ^ n := by
        simp only [f, smul_add, smul_sub]; ring
      show |f (a + b) n + f (a - b) n - 2 * f a n - 2 * f b n| ≤ 2 * C * (1 / 4) ^ n
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 4) ^ n)]
      gcongr
      exact s1 _ _
    rw [mul_zero, abs_nonpos_iff] at this
    linarith
  have w358612 : ∀ a (n : ℕ), Q (n • a) = n ^ 2 * Q a ∧ Q ((n + 1) • a) = (n + 1) ^ 2 * Q a := fun a n => by
    induction n with
    | zero =>
      have := w105579 0 0
      rw [add_zero, sub_zero] at this
      simp only [zero_smul, zero_add, one_smul, Nat.cast_zero]
      exact ⟨by linarith, by ring⟩
    | succ n ih =>
      have := w105579 ((n + 1) • a) a
      rw [← succ_nsmul, show (n + 1) • a - a = n • a by rw [succ_nsmul, add_sub_cancel_right], ih.1, ih.2] at this
      push_cast
      exact ⟨ih.2, by linarith⟩
  refine ⟨fun a => Q a / 2, fun a => ?_, fun a b => by linarith [w105579 a b], fun a => by rw [← hs, mul_div_cancel₀ _ two_ne_zero]; exact w087246 a⟩
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ((eventually_ge_atTop 1).mono fun n hn => ?_) (tendsto_const_div_atTop_nhds_zero_nat (|o a| + 3 * C)))
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have a1 := abs_le.1 (w087246 (n • a))
  have a2 := abs_le.1 (w538570 a n)
  have a3 := mul_le_mul_of_nonneg_right n1 C0
  have w560602 := mul_nonneg (zero_le_one.trans n1) (abs_nonneg (o a))
  rw [(w358612 a n).1, hs] at a1
  rw [ho (n • a)] at a2
  have e : h (n • a) / n ^ 2 - Q a / 2 = (h (n • a) - n ^ 2 * Q a / 2) / n / n := by field_simp
  rw [Real.dist_eq, e, abs_div, abs_div, abs_of_pos (zero_lt_one.trans_le n1)]
  gcongr
  rw [div_le_iff₀ (zero_lt_one.trans_le n1)]
  exact abs_le.2 ⟨by linarith [a1.1, a2.1], by linarith [a1.2, a2.2]⟩
theorem w249175.P.w914363 : w249175.w665054 := by
  intro T _ h C h0 hh
  obtain ⟨q, t, p, b⟩ := w249175.P.w333723.v537254 h C hh
  have e : w249175.w626589 h = q := funext fun a => (t a).limUnder_eq
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hh 0 0)
  rw [w249175.w483981, e]
  exact ⟨⟨t, fun a => ge_of_tendsto' (t a) fun n => div_nonneg (h0 _) (sq_nonneg _), p⟩, fun a => (b a).trans (by linarith)⟩
