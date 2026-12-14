module
public import Mathlib

@[expose] public section

namespace w883580

open Real

theorem w714036 {n : ℕ} (hn : n ≠ 0) :
    log (n : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * log p := by
  conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hn]
  simp only [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
  rw [Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
    exact_mod_cast pow_ne_zero _ hp0

theorem w571478 (N : ℕ) :
    ∑ p ∈ Finset.Ioc 0 N with p.Prime, ((N / p : ℕ) : ℝ) * log p ≤ log (N.factorial : ℝ) := by
  rw [w714036 (Nat.factorial_ne_zero N)]
  have hsub : N.factorial.primeFactors ⊆ {p ∈ Finset.Ioc 0 N | p.Prime} := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨hpp.pos, (Nat.Prime.dvd_factorial hpp).mp hdvd⟩, hpp⟩
  rw [Finset.sum_subset hsub (f := fun p => (N.factorial.factorization p : ℝ) * log p) ?_]
  · refine Finset.sum_le_sum fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨_, w237598⟩, hpp⟩ := hp
    have w463900 : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    refine mul_le_mul_of_nonneg_right ?_ w463900
    rw [Nat.factorization_factorial hpp (Nat.lt_succ_self (Nat.log p N))]
    have h1 : 1 ∈ Finset.Ico 1 (Nat.log p N + 1) := by
      simp only [Finset.mem_Ico, le_refl, true_and]
      exact Nat.succ_lt_succ (Nat.log_pos hpp.one_lt w237598)
    have h := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
    simp only [pow_one] at h
    exact_mod_cast h
  · intro p _ hnot
    have h0 : N.factorial.factorization p = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    simp [h0]

theorem w536035 : log (4 : ℝ) < 2 := by
  have h : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [h]
  linarith [Real.log_two_lt_d9]

theorem w093529 {Z : ℝ} (w512847 : 0 ≤ Z) : ∑ p ∈ Finset.Ioc 0 ⌊Z⌋₊ with p.Prime, log p ≤ 2 * Z := by
  have h : Chebyshev.theta Z ≤ log 4 * Z := Chebyshev.theta_le_log4_mul_x w512847
  calc ∑ p ∈ Finset.Ioc 0 ⌊Z⌋₊ with p.Prime, log (p : ℝ) = Chebyshev.theta Z := rfl
    _ ≤ log 4 * Z := h
    _ ≤ 2 * Z := mul_le_mul_of_nonneg_right w536035.le w512847

theorem w030446 {Z : ℝ} (w512847 : 1 ≤ Z) :
    ∑ p ∈ Finset.Ioc 0 ⌊Z⌋₊ with p.Prime, log p / p ≤ 2 * log Z + 2 := by
  set N := ⌊Z⌋₊ with w902749
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using w512847)
  have w128625 : (0 : ℝ) < N := by exact_mod_cast hN1
  have w449987 : (N : ℝ) ≤ Z := Nat.floor_le (by linarith)
  have w618006 : log (N.factorial : ℝ) ≤ N * log N := by
    have h : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    calc log (N.factorial : ℝ) ≤ log ((N : ℝ) ^ N) :=
          Real.log_le_log (by exact_mod_cast Nat.factorial_pos N) h
      _ = N * log N := Real.log_pow N _
  have w962453 : ∑ p ∈ Finset.Ioc 0 N with p.Prime, log (p : ℝ) ≤ log 4 * N := by
    have h := Chebyshev.theta_le_log4_mul_x w128625.le
    simpa [Chebyshev.theta, Nat.floor_natCast] using h
  have w036682 := w571478 N
  have w800715 : ∑ p ∈ Finset.Ioc 0 N with p.Prime, ((N : ℝ) * (log p / p) - log p) ≤
      ∑ p ∈ Finset.Ioc 0 N with p.Prime, ((N / p : ℕ) : ℝ) * log p := by
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.1.1
    have w463900 : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
    have w157548 : (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
      have h' : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast Nat.lt_div_mul_add hp.1.1
      rw [div_sub_one hp0.ne', div_le_iff₀ hp0]
      linarith
    calc (N : ℝ) * (log p / p) - log p = ((N : ℝ) / p - 1) * log p := by field_simp
      _ ≤ ((N / p : ℕ) : ℝ) * log p := mul_le_mul_of_nonneg_right w157548 w463900
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at w800715
  have hS : ∑ p ∈ Finset.Ioc 0 N with p.Prime, log (p : ℝ) / p ≤ log N + log 4 := by
    refine le_of_mul_le_mul_left ?_ w128625
    rw [mul_add]
    linarith
  have w587115 : log (N : ℝ) ≤ log Z := Real.log_le_log w128625 w449987
  have w985095 : 0 ≤ log Z := Real.log_nonneg w512847
  linarith [w536035]

theorem w928143 {κ : ℝ → ℝ} (hκ : ∀ y, 0 < y → 0 ≤ κ y ∧ κ y ≤ 4 + max (log y) 0)
    {c m : ℝ} (hc : 0 < c) (hm : 1 ≤ m) :
    ∑ p ∈ Finset.Ioo 0 ⌈8 * c * m⌉₊ with p.Prime, log p * (κ (m ^ 2 / p) / m ^ 2) ≤
      16 * c * (4 + 2 * log m) / m := by
  have hm0 : 0 < m := by linarith
  have w496657 : 0 ≤ log m := Real.log_nonneg hm
  have hA : 0 ≤ (4 + 2 * log m) / m ^ 2 := div_nonneg (by linarith) (by positivity)
  have w220495 : ∀ p ∈ {p ∈ Finset.Ioo 0 ⌈8 * c * m⌉₊ | p.Prime},
      log p * (κ (m ^ 2 / p) / m ^ 2) ≤ log p * ((4 + 2 * log m) / m ^ 2) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.2.one_lt.le
    have hp0 : (0 : ℝ) < p := by linarith
    have w800614 : 0 ≤ log (p : ℝ) := Real.log_nonneg hp1
    obtain ⟨_, h1⟩ := hκ (m ^ 2 / p) (by positivity)
    have w289965 : max (log (m ^ 2 / p)) 0 ≤ 2 * log m := by
      refine max_le ?_ (by linarith)
      rw [Real.log_div (by positivity) hp0.ne', Real.log_pow]
      have := Real.log_nonneg hp1
      push_cast
      linarith
    refine mul_le_mul_of_nonneg_left ?_ w800614
    gcongr
    linarith
  have hsub : ∑ p ∈ Finset.Ioo 0 ⌈8 * c * m⌉₊ with p.Prime, log (p : ℝ) ≤
      ∑ p ∈ Finset.Ioc 0 ⌊8 * c * m⌋₊ with p.Prime, log (p : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ioc] at hp ⊢
      exact ⟨⟨hp.1.1, Nat.le_floor (Nat.lt_ceil.mp hp.1.2).le⟩, hp.2⟩
    · intro p _ _
      exact Real.log_natCast_nonneg p
  calc _ ≤ ∑ p ∈ Finset.Ioo 0 ⌈8 * c * m⌉₊ with p.Prime, log (p : ℝ) * ((4 + 2 * log m) / m ^ 2) :=
        Finset.sum_le_sum w220495
    _ = (∑ p ∈ Finset.Ioo 0 ⌈8 * c * m⌉₊ with p.Prime, log (p : ℝ)) * ((4 + 2 * log m) / m ^ 2) := by
        rw [Finset.sum_mul]
    _ ≤ (2 * (8 * c * m)) * ((4 + 2 * log m) / m ^ 2) :=
        mul_le_mul_of_nonneg_right (hsub.trans (w093529 (by positivity))) hA
    _ = 16 * c * (4 + 2 * log m) / m := by
        field_simp
        ring

theorem w949344 {κ : ℝ → ℝ}
    (hκ : ∀ y₀ y₁, 0 < y₀ → 0 < y₁ → |κ y₁ / y₁ - κ y₀ / y₀| ≤ 8 * |log (y₁ / y₀)|) {x x₀ Z : ℝ}
    (hx₀ : 0 < x₀) (hx : x₀ ≤ x) (hx' : x ≤ x₀ * (1 + 3 / √x₀)) (w512847 : 1 ≤ Z) :
    ∑ p ∈ Finset.Ioc 0 ⌊Z⌋₊ with p.Prime, log p * |κ (x / p) / x - κ (x₀ / p) / x₀| ≤
      24 * (2 * log Z + 2) / √x₀ := by
  have hxpos : 0 < x := lt_of_lt_of_le hx₀ hx
  have hsq : 0 < √x₀ := Real.sqrt_pos.mpr hx₀
  have w502249 : log (x / x₀) ≤ 3 / √x₀ := by
    have h1 : x / x₀ ≤ 1 + 3 / √x₀ := by
      rw [div_le_iff₀ hx₀]
      linarith
    calc log (x / x₀) ≤ log (1 + 3 / √x₀) := Real.log_le_log (div_pos hxpos hx₀) h1
      _ ≤ 3 / √x₀ := by
          have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + 3 / √x₀ by positivity)
          linarith
  have w823810 : 0 ≤ log (x / x₀) := Real.log_nonneg (by rw [le_div_iff₀ hx₀]; linarith)
  have w220495 : ∀ p ∈ {p ∈ Finset.Ioc 0 ⌊Z⌋₊ | p.Prime},
      log p * |κ (x / p) / x - κ (x₀ / p) / x₀| ≤ 24 / √x₀ * (log p / p) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.1.1
    have hpne : (p : ℝ) ≠ 0 := hp0.ne'
    have w288221 : x ≠ 0 := hxpos.ne'
    have w498349 : x₀ ≠ 0 := hx₀.ne'
    have w800614 : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
    have hk := hκ (x₀ / p) (x / p) (div_pos hx₀ hp0) (div_pos hxpos hp0)
    have he1 : κ (x / p) / x = κ (x / p) / (x / p) / p := by field_simp
    have he0 : κ (x₀ / p) / x₀ = κ (x₀ / p) / (x₀ / p) / p := by field_simp
    have hq : x / p / (x₀ / p) = x / x₀ := by field_simp
    rw [he1, he0, ← sub_div, abs_div, abs_of_pos hp0]
    rw [hq, abs_of_nonneg w823810] at hk
    calc log (p : ℝ) * (|κ (x / p) / (x / p) - κ (x₀ / p) / (x₀ / p)| / p) ≤
          log (p : ℝ) * (8 * (3 / √x₀) / p) := by
          gcongr
          linarith
      _ = 24 / √x₀ * (log p / p) := by ring
  calc _ ≤ ∑ p ∈ Finset.Ioc 0 ⌊Z⌋₊ with p.Prime, 24 / √x₀ * (log (p : ℝ) / p) := Finset.sum_le_sum w220495
    _ = 24 / √x₀ * ∑ p ∈ Finset.Ioc 0 ⌊Z⌋₊ with p.Prime, log (p : ℝ) / p := by rw [Finset.mul_sum]
    _ ≤ 24 / √x₀ * (2 * log Z + 2) := by
        gcongr
        exact w030446 w512847
    _ = 24 * (2 * log Z + 2) / √x₀ := by ring

end w883580
