module
public import P.M10717

@[expose] public section


namespace w387988.w875162.w618339

open Real

theorem w704163 (z : ℂ) : ‖Complex.sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  have w795422 : (Complex.sin z).re = Real.sin z.re * Real.cosh z.im := by
    rw [Complex.sin_eq]; simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh]
  have w588651 : (Complex.sin z).im = Real.cos z.re * Real.sinh z.im := by
    rw [Complex.sin_eq]; simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh]
  rw [Complex.sq_norm, Complex.normSq_apply, w795422, w588651]
  have h1 := Real.sin_sq_add_cos_sq z.re
  have h2 := Real.cosh_sq z.im
  linear_combination (Real.sinh z.im ^ 2) * h1 + Real.sin z.re ^ 2 * h2

theorem w688132 (z : ℂ) : ‖Complex.sin z‖ ^ 2 ≤ Real.exp (2 * |z.im|) := by
  rw [w704163]
  have hc : Real.cosh z.im ≤ Real.exp |z.im| := by
    rw [Real.cosh_eq]
    have := Real.exp_le_exp.mpr (le_abs_self z.im)
    have := Real.exp_le_exp.mpr (neg_le_abs z.im)
    linarith
  have h2 := Real.cosh_sq z.im
  have hs := Real.sin_sq_le_one z.re
  have h0 : 0 ≤ Real.cosh z.im := (Real.cosh_pos _).le
  calc Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 ≤ Real.cosh z.im ^ 2 := by linarith
    _ ≤ Real.exp |z.im| ^ 2 := pow_le_pow_left₀ h0 hc 2
    _ = Real.exp (2 * |z.im|) := by rw [← Real.exp_nat_mul]; norm_num

theorem w786702 (z : ℂ) : z.im ^ 2 ≤ ‖Complex.sin z‖ ^ 2 := by
  rw [w704163]
  have : z.im ^ 2 ≤ Real.sinh z.im ^ 2 := by
    rcases le_total 0 z.im with h | h
    · have := Real.self_le_sinh_iff.mpr h
      nlinarith
    · have := Real.sinh_le_self_iff.mpr h
      have : Real.sinh z.im ≤ 0 := Real.sinh_nonpos_iff.mpr h
      nlinarith
  nlinarith [sq_nonneg (Real.sin z.re)]

theorem w014183 {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖Complex.sin z‖ ≤ 2 * ‖z‖ := by
  have h := Complex.sin_bound hz
  have h3 : ‖z - z ^ 3 / 6‖ ≤ ‖z‖ + ‖z‖ ^ 3 / 6 := by
    calc ‖z - z ^ 3 / 6‖ ≤ ‖z‖ + ‖z ^ 3 / 6‖ := norm_sub_le _ _
      _ = ‖z‖ + ‖z‖ ^ 3 / 6 := by simp [norm_pow]
  have h0 := norm_nonneg z
  have e1 : ‖z‖ ^ 3 ≤ ‖z‖ := by nlinarith [pow_le_one₀ h0 hz (n := 2)]
  have e2 : ‖z‖ ^ 5 ≤ ‖z‖ := by
    calc ‖z‖ ^ 5 = ‖z‖ * ‖z‖ ^ 4 := by ring
      _ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ h0 hz) h0
      _ = ‖z‖ := mul_one _
  calc ‖Complex.sin z‖ = ‖(Complex.sin z - (z - z ^ 3 / 6)) + (z - z ^ 3 / 6)‖ := by ring_nf
    _ ≤ ‖Complex.sin z - (z - z ^ 3 / 6)‖ + ‖z - z ^ 3 / 6‖ := norm_add_le _ _
    _ ≤ 2 * ‖z‖ := by linarith


noncomputable def w960153 (σ : ℂ) (K : ℕ) (t : ℂ) : ℂ :=
  ∏ k ∈ Finset.Icc (-(K : ℤ)) K, Complex.sin (π * (t + 1 / 2 - k * σ))

theorem w159260 (σ t : ℂ) (k : ℤ) :
    ((π : ℂ) * (t + 1 / 2 - k * σ)).im = π * (t.im - k * σ.im) := by
  simp [Complex.mul_im]

theorem w319392 (σ t : ℂ) :
    ((π : ℂ) * (t + 1 / 2 - ((0 : ℤ) : ℂ) * σ)).re = π * t.re + π / 2 := by
  simp [Complex.mul_re]; ring

theorem v332365 (K : ℕ) : (Finset.Icc (-(K : ℤ)) K).card = 2 * K + 1 := by
  rw [Int.card_Icc]; omega

theorem w770773 (σ : ℂ) (K : ℕ) : Differentiable ℂ (w960153 σ K) := by
  unfold w960153
  fun_prop

theorem w746089 (σ : ℂ) (K : ℕ) (t : ℂ) :
    w960153 σ K (t + 1) ^ 2 = w960153 σ K t ^ 2 := by
  unfold w960153
  rw [← Finset.prod_pow, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun k _ => ?_
  have : (π : ℂ) * (t + 1 + 1 / 2 - k * σ) = π * (t + 1 / 2 - k * σ) + π := by ring
  rw [this, Complex.sin_add_pi, neg_sq]

theorem w169524 (σ : ℂ) (K : ℕ) (j k : ℤ) (hk : |k| ≤ K) :
    w960153 σ K (j - 1 / 2 + k * σ) = 0 := by
  unfold w960153
  refine Finset.prod_eq_zero (i := k) (Finset.mem_Icc.mpr (abs_le.mp hk)) ?_
  have : (π : ℂ) * (j - 1 / 2 + k * σ + 1 / 2 - k * σ) = j * π := by ring
  rw [this, Complex.sin_int_mul_pi]

theorem w377501 (σ t : ℂ) (j k : ℤ) :
    ‖Complex.sin (π * (t + 1 / 2 - k * σ))‖ = ‖Complex.sin (π * (t - (j - 1 / 2 + k * σ)))‖ := by
  have : (π : ℂ) * (t + 1 / 2 - k * σ) = π * (t - (j - 1 / 2 + k * σ)) + j * π := by ring
  rw [this, Complex.sin_add, Complex.sin_int_mul_pi, mul_zero, add_zero, norm_mul]
  have h := Complex.sin_sq_add_cos_sq ((j : ℂ) * π)
  rw [Complex.sin_int_mul_pi] at h
  have h1 : ‖Complex.cos (j * π)‖ ^ 2 = 1 := by
    rw [← norm_pow]; simp at h; rcases h with h | h <;> simp [h]
  have h2 : ‖Complex.cos (j * π)‖ = 1 := by
    have := norm_nonneg (Complex.cos (j * π))
    nlinarith
  rw [h2, mul_one]

theorem w514722 (σ : ℂ) (K : ℕ) (t : ℂ) :
    ‖w960153 σ K t ^ 2‖ = ∏ k ∈ Finset.Icc (-(K : ℤ)) K, ‖Complex.sin (π * (t + 1 / 2 - k * σ))‖ ^ 2 := by
  rw [norm_pow, w960153, norm_prod, Finset.prod_pow]

theorem w713612 (σ t : ℂ) (K : ℕ) (k : ℤ) (hk : k ∈ Finset.Icc (-(K : ℤ)) K) :
    ‖Complex.sin (π * (t + 1 / 2 - k * σ))‖ ^ 2 ≤ Real.exp (2 * π * (|t.im| + K * |σ.im|)) := by
  refine (w688132 _).trans (Real.exp_le_exp.mpr ?_)
  rw [w159260]
  have hk' : |(k : ℝ)| ≤ K := by
    have := abs_le.mpr (Finset.mem_Icc.mp hk); exact_mod_cast this
  have h1 : |t.im - k * σ.im| ≤ |t.im| + K * |σ.im| := by
    calc |t.im - k * σ.im| ≤ |t.im| + |k * σ.im| := abs_sub _ _
      _ = |t.im| + |(k : ℝ)| * |σ.im| := by rw [abs_mul]
      _ ≤ |t.im| + K * |σ.im| := by gcongr
  rw [abs_mul, abs_of_pos Real.pi_pos]
  nlinarith [Real.pi_pos]

theorem w599065 (σ t : ℂ) (K : ℕ) :
    ‖w960153 σ K t ^ 2‖ ≤ Real.exp (2 * π * (2 * K + 1) * (|t.im| + K * |σ.im|)) := by
  rw [w514722]
  calc ∏ k ∈ Finset.Icc (-(K : ℤ)) K, ‖Complex.sin (π * (t + 1 / 2 - k * σ))‖ ^ 2
      ≤ ∏ k ∈ Finset.Icc (-(K : ℤ)) K, Real.exp (2 * π * (|t.im| + K * |σ.im|)) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun k hk => w713612 σ t K k hk)
    _ = Real.exp (2 * π * (2 * K + 1) * (|t.im| + K * |σ.im|)) := by
        rw [Finset.prod_const, v332365, ← Real.exp_nat_mul]; push_cast; ring_nf

theorem w478558 (σ t : ℂ) (K : ℕ) (j k : ℤ) (hk : |k| ≤ K)
    (ht : π * ‖t - (j - 1 / 2 + k * σ)‖ ≤ 1) :
    ‖w960153 σ K t ^ 2‖ ≤ (2 * π * ‖t - (j - 1 / 2 + k * σ)‖) ^ 2 *
      Real.exp (2 * π * (2 * K + 1) * (|t.im| + K * |σ.im|)) := by
  classical
  have hmem : k ∈ Finset.Icc (-(K : ℤ)) K := Finset.mem_Icc.mpr (abs_le.mp hk)
  set B := Real.exp (2 * π * (|t.im| + K * |σ.im|))
  have hB : 1 ≤ B := Real.one_le_exp (by positivity)
  rw [w514722, ← Finset.mul_prod_erase _ _ hmem]
  have h1 : ‖Complex.sin (π * (t + 1 / 2 - k * σ))‖ ^ 2 ≤ (2 * π * ‖t - (j - 1 / 2 + k * σ)‖) ^ 2 := by
    rw [w377501 σ t j k]
    have hn : ‖(π : ℂ) * (t - (j - 1 / 2 + k * σ))‖ = π * ‖t - (j - 1 / 2 + k * σ)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have := w014183 (hn ▸ ht)
    rw [hn] at this
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  have h2 : ∏ x ∈ (Finset.Icc (-(K : ℤ)) K).erase k, ‖Complex.sin (π * (t + 1 / 2 - x * σ))‖ ^ 2 ≤
      Real.exp (2 * π * (2 * K + 1) * (|t.im| + K * |σ.im|)) := by
    calc _ ≤ ∏ x ∈ (Finset.Icc (-(K : ℤ)) K).erase k, B :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity)
            (fun x hx => w713612 σ t K x (Finset.mem_of_mem_erase hx))
      _ = B ^ (2 * K) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem hmem, v332365]; rfl
      _ ≤ B ^ (2 * K + 1) := pow_le_pow_right₀ hB (by omega)
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)

theorem w177291 (σ t : ℂ) (K : ℕ) (l : ℝ) (hl : 1 ≤ l) (hσ : 1 / (2 * l) ≤ |σ.im|)
    (ht : ‖t‖ ≤ 1 / (8 * l)) : (1 / (8 * l)) ^ (2 * (2 * K + 1)) ≤ ‖w960153 σ K t ^ 2‖ := by
  rw [w514722]
  have w308160 : 0 < l := by linarith
  have w795422 : |t.re| ≤ 1 / (8 * l) := (Complex.abs_re_le_norm t).trans ht
  have w588651 : |t.im| ≤ 1 / (8 * l) := (Complex.abs_im_le_norm t).trans ht
  have w376869 : 1 / (8 * l) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hc : ∀ k ∈ Finset.Icc (-(K : ℤ)) K,
      (1 / (8 * l)) ^ 2 ≤ ‖Complex.sin (π * (t + 1 / 2 - k * σ))‖ ^ 2 := by
    intro k _
    rcases eq_or_ne k 0 with rfl | hk
    · rw [w704163, w319392, Real.sin_add_pi_div_two]
      have hcos := Real.one_sub_sq_div_two_le_cos (x := π * t.re)
      have hp := Real.pi_lt_four
      have hp0 := Real.pi_pos
      have hx : |π * t.re| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos hp0]
        nlinarith [abs_nonneg t.re]
      have hx2 : (π * t.re) ^ 2 ≤ 1 / 4 := by
        have := sq_abs (π * t.re)
        nlinarith [abs_nonneg (π * t.re)]
      have w643135 : 0 ≤ 1 / (8 * l) := by positivity
      nlinarith [sq_nonneg (Real.sinh ((π : ℂ) * (t + 1 / 2 - ((0 : ℤ) : ℂ) * σ)).im)]
    · have w578897 : (1 : ℝ) ≤ |(k : ℝ)| := by
        have : 1 ≤ |k| := Int.one_le_abs hk
        exact_mod_cast this
      have w800715 : 3 / (8 * l) ≤ |t.im - k * σ.im| := by
        have e1 : |(k : ℝ) * σ.im| ≤ |t.im - k * σ.im| + |t.im| := by
          have := abs_sub (t.im) (t.im - k * σ.im)
          simp only [sub_sub_cancel] at this
          linarith [abs_sub_comm (t.im - k * σ.im) t.im, this]
        have e2 : 1 / (2 * l) ≤ |(k : ℝ) * σ.im| := by
          rw [abs_mul]; nlinarith [abs_nonneg σ.im]
        have w694113 : 3 / (8 * l) = 1 / (2 * l) - 1 / (8 * l) := by field_simp; norm_num
        linarith
      have hs := w786702 (π * (t + 1 / 2 - k * σ))
      rw [w159260] at hs
      have hsq : (3 / (8 * l)) ^ 2 ≤ (t.im - k * σ.im) ^ 2 := by
        have := sq_abs (t.im - k * σ.im)
        nlinarith [div_pos (by norm_num : (0:ℝ) < 3) (by positivity : (0:ℝ) < 8 * l)]
      have hp := Real.pi_gt_three
      have w033666 : (1 / (8 * l)) ^ 2 ≤ (π * (t.im - k * σ.im)) ^ 2 := by
        rw [mul_pow]
        have : (1 / (8 * l)) ^ 2 ≤ (3 / (8 * l)) ^ 2 := by
          gcongr; norm_num
        have w004267 : (1 : ℝ) ≤ π ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_right w004267 (sq_nonneg (t.im - k * σ.im))
        linarith
      linarith
  calc (1 / (8 * l)) ^ (2 * (2 * K + 1)) = ∏ k ∈ Finset.Icc (-(K : ℤ)) K, (1 / (8 * l)) ^ 2 := by
        rw [Finset.prod_const, v332365, ← pow_mul]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) hc



open Real Filter Topology

theorem w925867 (Λ : PeriodPair) (l : ℝ) (w418967 : w707386 Λ) (hl : 1 ≤ l)
    (hτ : ‖Λ.ω₂ / Λ.ω₁‖ ≤ l) :
    1 / (2 * l) ≤ |(Λ.ω₂ / Λ.ω₁).im| ∧ 1 / (2 * l) ≤ |(Λ.ω₁ / Λ.ω₂).im| := by
  have h1 : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
  have hn : 1 ≤ ‖Λ.ω₂ / Λ.ω₁‖ := by
    rw [norm_div, one_le_div (norm_pos_iff.mpr h1)]; exact w418967.1
  set τ := Λ.ω₂ / Λ.ω₁
  have hx : |τ.re| ≤ 1 / 2 := w418967.2
  have hsq : ‖τ‖ ^ 2 = τ.re ^ 2 + τ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hx2 : τ.re ^ 2 ≤ 1 / 4 := by
    have := sq_abs τ.re; nlinarith [abs_nonneg τ.re]
  have hy2 : 3 / 4 ≤ τ.im ^ 2 := by nlinarith
  have hy : 1 / 2 ≤ |τ.im| := by
    have := sq_abs τ.im; nlinarith [abs_nonneg τ.im]
  have w352298 : |τ.im| ≤ l := (Complex.abs_im_le_norm τ).trans hτ
  have w667311 : 1 / (2 * l) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨w667311.trans hy, ?_⟩
  have hinv : Λ.ω₁ / Λ.ω₂ = τ⁻¹ := by rw [inv_div]
  rw [hinv, Complex.inv_im, Complex.normSq_apply, abs_div, abs_neg]
  have hpos : 0 < τ.re * τ.re + τ.im * τ.im := by nlinarith
  rw [abs_of_pos hpos, div_le_div_iff₀ (by positivity) hpos]
  have := sq_abs τ.im
  nlinarith [abs_nonneg τ.im]

theorem w543692 (p : ℕ) (Λ : PeriodPair) (ω σ : ℂ) (a : Fin 2 → ZMod p) (hp : Odd p)
    (w675528 : ω = Λ.ω₁ ∧ σ = Λ.ω₂ / Λ.ω₁ ∨ ω = Λ.ω₂ ∧ σ = Λ.ω₁ / Λ.ω₂) (w : ℂ) (hw : w ∈ Λ.lattice) :
    ∃ j k : ℤ, ∀ t : ℂ,
      ω / 2 + t * ω / p + w030968 Λ a - w = ω / p * (t - (j - 1 / 2 + k * σ)) := by
  have h1 : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
  have h2 : Λ.ω₂ ≠ 0 := by simpa using Λ.indep.ne_zero 1
  obtain ⟨r, rfl⟩ := hp
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
  have hp0 : ((2 * r + 1 : ℕ) : ℂ) ≠ 0 := by norm_cast
  unfold w030968
  rcases w675528 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨(2 * r + 1) * m - r - (a 0).val, (2 * r + 1) * n - (a 1).val, fun t => ?_⟩
    field_simp
    push_cast
    ring
  · refine ⟨(2 * r + 1) * n - r - (a 1).val, (2 * r + 1) * m - (a 0).val, fun t => ?_⟩
    field_simp
    push_cast
    ring

theorem w536542 (σ : ℂ) (j k : ℤ) : ((j : ℂ) - 1 / 2 + k * σ).im = k * σ.im := by
  simp

theorem w745471 (σ : ℂ) (l : ℝ) (hl : 1 ≤ l) (hσ : 1 / (2 * l) ≤ |σ.im|) (j k j' k' : ℤ)
    (w713276 : ¬ (j = j' ∧ k = k')) :
    1 / (2 * l) ≤ ‖((j : ℂ) - 1 / 2 + k * σ) - (j' - 1 / 2 + k' * σ)‖ := by
  have w667311 : 1 / (2 * l) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  by_cases hk : k = k'
  · subst hk
    have hj : j ≠ j' := fun h => w713276 ⟨h, rfl⟩
    have : ((j : ℂ) - 1 / 2 + k * σ) - (j' - 1 / 2 + k * σ) = ((j - j' : ℤ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.norm_intCast]
    have : (1 : ℝ) ≤ |((j - j' : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hj)
    linarith
  · refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im, w536542, w536542, ← sub_mul, abs_mul]
    have : (1 : ℝ) ≤ |((k : ℝ) - k')| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk)
    nlinarith [abs_nonneg σ.im]

theorem w646245 (σ : ℂ) (Y : ℝ) (k : ℤ) (hσ : 0 < |σ.im|) (h : |(k : ℝ)| * |σ.im| ≤ Y + 2) :
    |k| ≤ (⌊(Y + 2) / |σ.im|⌋₊ : ℕ) := by
  have h1 : ((k.natAbs : ℕ) : ℝ) ≤ (Y + 2) / |σ.im| := by
    rw [le_div_iff₀ hσ, Nat.cast_natAbs, Int.cast_abs]; exact h
  have h2 : k.natAbs ≤ ⌊(Y + 2) / |σ.im|⌋₊ := Nat.le_floor h1
  rw [Int.abs_eq_natAbs]; exact_mod_cast h2

open scoped Classical in
noncomputable def w805289 (Λ : PeriodPair) (c β : ℂ) (h : ℂ → ℂ) (u : ℂ) : ℂ :=
  if c * u + β ∈ Λ.lattice then limUnder (𝓝[≠] u) (fun v => h v * Λ.weierstrassP (c * v + β))
  else h u * Λ.weierstrassP (c * u + β)

theorem w885452 (Λ : PeriodPair) (c β : ℂ) (hc : c ≠ 0) (t₀ : ℂ) :
    ∀ᶠ u in 𝓝[≠] t₀, c * u + β ∉ Λ.lattice := by
  have hcont : Continuous fun u : ℂ => c * u + β := by fun_prop
  have h1 : (fun u : ℂ => c * u + β) ⁻¹' (Λ.lattice \ {c * t₀ + β} : Set ℂ)ᶜ ∈ 𝓝 t₀ :=
    hcont.continuousAt.preimage_mem_nhds (Λ.compl_lattice_sdiff_singleton_mem_nhds _)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with u hu w713276 hmem
  apply hu
  refine ⟨hmem, fun heq => w713276 ?_⟩
  have : c * u = c * t₀ := by simpa using heq
  exact mul_left_cancel₀ hc this

theorem w024569 (Λ : PeriodPair) (c β : ℂ) (h : ℂ → ℂ)
    (hh : Differentiable ℂ h) (t₀ : ℂ) (ht : c * t₀ + β ∉ Λ.lattice) :
    AnalyticAt ℂ (w805289 Λ c β h) t₀ := by
  have hcont : Continuous fun u : ℂ => c * u + β := by fun_prop
  have hopen : IsOpen ((fun u : ℂ => c * u + β) ⁻¹' (Λ.lattice : Set ℂ)ᶜ) :=
    Λ.isClosed_lattice.isOpen_compl.preimage hcont
  have hP : AnalyticAt ℂ (fun u => Λ.weierstrassP (c * u + β)) t₀ :=
    (Λ.analyticOnNhd_weierstrassP _ ht).comp (f := fun u => c * u + β) (by fun_prop)
  have hF : AnalyticAt ℂ (fun u => h u * Λ.weierstrassP (c * u + β)) t₀ :=
    (hh.analyticAt t₀).mul hP
  refine hF.congr ?_
  filter_upwards [hopen.mem_nhds ht] with u hu
  simp only [w805289, ite_eq_right (show c * u + β ∉ Λ.lattice from hu)]

theorem w752914 (Λ : PeriodPair) (c β : ℂ) (hc : c ≠ 0) (P : ℂ → ℂ)
    (hP : Differentiable ℂ P) (t₀ : ℂ) (hP₀ : P t₀ = 0) (ht : c * t₀ + β ∈ Λ.lattice) :
    AnalyticAt ℂ (w805289 Λ c β fun u => P u ^ 2) t₀ := by
  set w := c * t₀ + β with hw
  set D := dslope P t₀
  have w883164 : ∀ u, P u = (u - t₀) * D u := by
    intro u
    have := sub_smul_dslope P t₀ u
    rw [hP₀, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hD : Differentiable ℂ D :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hP.differentiableOn)
  set H : ℂ → ℂ := fun u =>
    P u ^ 2 * (Λ.weierstrassPExcept w (c * u + β) - 1 / w ^ 2) + D u ^ 2 / c ^ 2
  have hE : AnalyticAt ℂ (fun u => Λ.weierstrassPExcept w (c * u + β)) t₀ :=
    (Λ.analyticAt_weierstrassPExcept w).comp (f := fun u => c * u + β) (by fun_prop)
  have hH : AnalyticAt ℂ H t₀ :=
    (((hP.analyticAt t₀).pow 2).mul (hE.sub analyticAt_const)).add
      (((hD.analyticAt t₀).pow 2).div analyticAt_const (pow_ne_zero 2 hc))
  have hFH : ∀ u, u ≠ t₀ → P u ^ 2 * Λ.weierstrassP (c * u + β) = H u := by
    intro u hu
    have hsub : u - t₀ ≠ 0 := sub_ne_zero.mpr hu
    have he := Λ.weierstrassPExcept_add ⟨w, ht⟩ (c * u + β)
    simp only at he
    rw [← he, w883164 u]
    have : c * u + β - w = c * (u - t₀) := by rw [hw]; ring
    simp only [H, w883164 u, this]
    field_simp
    ring
  have hT : Tendsto (fun u => P u ^ 2 * Λ.weierstrassP (c * u + β)) (𝓝[≠] t₀) (𝓝 (H t₀)) := by
    refine (hH.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu using (hFH u hu).symm
  have hG₀ : w805289 Λ c β (fun u => P u ^ 2) t₀ = H t₀ := by
    rw [w805289, ite_eq_left ht]; exact hT.limUnder_eq
  refine hH.congr ?_
  have w000881 := eventually_nhdsWithin_iff.mp (w885452 Λ c β hc t₀)
  filter_upwards [w000881] with u hu
  by_cases hut : u = t₀
  · rw [hut, hG₀]
  · rw [w805289, ite_eq_right (hu hut)]; exact (hFH u hut).symm

theorem w235464 (Λ : PeriodPair) (c β : ℂ) (hc : c ≠ 0) (h : ℂ → ℂ) (t₀ : ℂ)
    (hA : AnalyticAt ℂ (w805289 Λ c β h) t₀) (M : ℝ)
    (hM : ∀ᶠ u in 𝓝[≠] t₀, c * u + β ∉ Λ.lattice → ‖h u * Λ.weierstrassP (c * u + β)‖ ≤ M) :
    ‖w805289 Λ c β h t₀‖ ≤ M := by
  have w000881 : ∀ᶠ u in 𝓝[≠] t₀, ‖w805289 Λ c β h u‖ ≤ M := by
    filter_upwards [w885452 Λ c β hc t₀, hM] with u hu w344452
    rw [w805289, ite_eq_right hu]; exact w344452 hu
  exact le_of_tendsto (hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).norm w000881

end w387988.w875162.w618339
