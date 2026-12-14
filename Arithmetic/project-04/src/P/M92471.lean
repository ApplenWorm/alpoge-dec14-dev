import P.M17190

noncomputable section

open Filter Topology Finset

namespace w439130.w705092.v262492

private lemma w384460 (g : ℝ → ℝ) (k m : ℕ) :
    (fwdDiff 1)^[k] (fun j : ℕ => g j) m = (fwdDiff 1)^[k] g (m : ℝ) := by
  simp [fwdDiff_iter_eq_sum_shift]

private lemma w302784 (f g : ℕ → ℝ) (k m : ℕ) :
    (fwdDiff 1)^[k] (fun j => f j - g j) m = (fwdDiff 1)^[k] f m - (fwdDiff 1)^[k] g m := by
  simp [fwdDiff_iter_eq_sum_shift, smul_sub, sum_sub_distrib]

private lemma w708488 (n : ℕ) (x : ℝ) :
    (fwdDiff (1 : ℝ))^[n] (fun r : ℝ => r ^ (n + 1)) x = (n + 1).factorial * (x + n / 2) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hΔ : (fwdDiff (1 : ℝ) fun r : ℝ => r ^ (n + 2)) =
        ∑ i ∈ range (n + 2), (n + 2).choose i • fun r : ℝ => r ^ i := by
      ext y
      simp [nsmul_eq_mul, fwdDiff, add_pow, sum_range_succ, mul_comm]
    rw [Function.iterate_succ_apply, hΔ, fwdDiff_iter_finsetSum, Finset.sum_apply,
      sum_range_succ, sum_range_succ, sum_eq_zero]
    · rw [fwdDiff_iter_const_smul, fwdDiff_iter_const_smul, zero_add, Pi.smul_apply, Pi.smul_apply,
        ih, fwdDiff_iter_eq_factorial, Pi.natCast_apply, nsmul_eq_mul, nsmul_eq_mul]
      have h2 : ((n + 2).choose n * n.factorial * 2 : ℕ) = (n + 2).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (show n ≤ n + 2 by omega)
        simpa [show n + 2 - n = 2 by omega] using this
      have h1 : (n + 2).choose (n + 1) = n + 2 := Nat.choose_succ_self_right (n + 1)
      have h3 : (n + 2).factorial = (n + 2) * (n + 1).factorial := Nat.factorial_succ (n + 1)
      rw [h1]
      have h2' : ((n + 2).choose n : ℝ) * n.factorial * 2 = (n + 2) * (n + 1).factorial := by
        exact_mod_cast h2.trans h3
      rw [show n + 1 + 1 = n + 2 by rfl, h3]
      push_cast
      linear_combination h2' / 2
    · intro i hi
      rw [fwdDiff_iter_const_smul, fwdDiff_iter_pow_eq_zero_of_lt (mem_range.mp hi)]
      simp

private lemma w817309 (f : ℕ → ℝ) (M : ℕ) :
    f (M + 1) = f 1 + ∑ j ∈ range M, fwdDiff 1 f (j + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ← add_assoc, ← ih]
    simp [fwdDiff]

private lemma w982567 (M k : ℕ) :
    ∑ j ∈ range M, (j.choose k : ℝ) = M.choose (k + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ' M k]
    push_cast
    ring

private lemma w289970 (n : ℕ) (f : ℕ → ℝ) (c : ℝ)
    (hf : ∀ m, 1 ≤ m → c ≤ (fwdDiff 1)^[n] f m) (M : ℕ) :
    ∑ k ∈ range n, (M.choose k : ℝ) * (fwdDiff 1)^[k] f 1 + M.choose n * c ≤ f (M + 1) := by
  induction n generalizing f M with
  | zero => simpa using hf (M + 1) (by omega)
  | succ n ih =>
    have hg : ∀ m, 1 ≤ m → c ≤ (fwdDiff 1)^[n] (fwdDiff 1 f) m := fun m hm => by
      simpa [Function.iterate_succ_apply] using hf m hm
    calc ∑ k ∈ range (n + 1), (M.choose k : ℝ) * (fwdDiff 1)^[k] f 1 + M.choose (n + 1) * c
        = f 1 + ∑ j ∈ range M, (∑ k ∈ range n, (j.choose k : ℝ) * (fwdDiff 1)^[k] (fwdDiff 1 f) 1
            + j.choose n * c) := by
          rw [sum_add_distrib, sum_comm, ← sum_mul, w982567, sum_range_succ']
          simp only [sum_mul, Function.iterate_succ_apply, ← w982567]
          simp
          ring
      _ ≤ f 1 + ∑ j ∈ range M, fwdDiff 1 f (j + 1) := by
          gcongr with j
          exact ih (fwdDiff 1 f) hg j
      _ = f (M + 1) := (w817309 f M).symm

private lemma w302110 (f : ℕ → ℝ) (A : ℝ) (k : ℕ)
    (hf : ∀ j ≤ k, |f (1 + j)| ≤ A) : |(fwdDiff 1)^[k] f 1| ≤ 2 ^ k * A := by
  rw [fwdDiff_iter_eq_sum_shift]
  calc _ ≤ ∑ j ∈ range (k + 1), |((-1 : ℤ) ^ (k - j) * k.choose j) • f (1 + j • 1)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range (k + 1), (k.choose j : ℝ) * A := by
        gcongr with j hj
        rw [zsmul_eq_mul]
        push_cast
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
        gcongr
        simpa using hf j (by simp at hj; omega)
    _ = 2 ^ k * A := by
        rw [← sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose k

private lemma w517385 (n : ℕ) (R : ℕ → ℝ) (h γ A : ℝ) (M : ℕ)
    (hR : ∀ m : ℕ, 1 ≤ m → m * h + (n * h + γ) / 2 ≤ (fwdDiff 1)^[n] R m)
    (hA : ∀ m ∈ Set.Icc 1 n, |R m - m ^ (n + 1) * h / (n + 1).factorial| ≤ A) :
    M.choose n * (γ / 2) - 2 ^ n * A * ∑ k ∈ Finset.range n, (M.choose k : ℝ) ≤
      R (M + 1) - (M + 1) ^ (n + 1) * h / (n + 1).factorial := by
  obtain ⟨P, w799076⟩ : ∃ P : ℕ → ℝ, P = fun m : ℕ => (m : ℝ) ^ (n + 1) * h / (n + 1).factorial :=
    ⟨_, rfl⟩
  have hP : ∀ m : ℕ, (fwdDiff 1)^[n] P m = h * (m + n / 2) := by
    intro m
    have w676923 : P = fun j : ℕ => ((h / (n + 1).factorial) • fun r : ℝ => r ^ (n + 1)) (j : ℝ) := by
      funext j
      simp only [w799076, Pi.smul_apply, smul_eq_mul]
      ring
    have hf : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
    rw [w676923, w384460, fwdDiff_iter_const_smul, Pi.smul_apply, w708488,
      smul_eq_mul]
    field_simp
  have hD : ∀ m, 1 ≤ m → γ / 2 ≤ (fwdDiff 1)^[n] (fun j => R j - P j) m := by
    intro m hm
    rw [w302784, hP]
    linarith [hR m hm]
  have key := w289970 n _ _ hD M
  have w220495 : ∀ k ∈ range n, -((M.choose k : ℝ) * (2 ^ n * A)) ≤
      (M.choose k : ℝ) * (fwdDiff 1)^[k] (fun j => R j - P j) 1 := by
    intro k hk
    have hk' := mem_range.mp hk
    have w671926 : 0 ≤ A := le_trans (abs_nonneg _) (hA 1 ⟨le_rfl, by omega⟩)
    have hb := w302110 (fun j => R j - P j) A k (fun j hj => by
      simpa [w799076] using hA (1 + j) ⟨by omega, by omega⟩)
    have h2 : (2 : ℝ) ^ k * A ≤ 2 ^ n * A :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk'.le) w671926
    have hneg := neg_abs_le ((fwdDiff 1)^[k] (fun j => R j - P j) 1)
    have hc : (0 : ℝ) ≤ M.choose k := by positivity
    nlinarith
  have hsum := sum_le_sum w220495
  rw [sum_neg_distrib, ← sum_mul] at hsum
  have w551916 : P (M + 1) = ((M : ℝ) + 1) ^ (n + 1) * h / (n + 1).factorial := by
    simp [w799076]
  rw [w551916] at key
  linarith

private lemma w413361 (n : ℕ) (R : ℕ → ℝ) (a b : ℝ)
    (hR : ∀ m : ℕ, 1 ≤ m → (fwdDiff 1)^[n] R m = m * a + b) :
    Tendsto (fun m : ℕ => (n + 1).factorial * R m / m ^ (n + 1)) atTop (𝓝 a) ∧
      (a = 0 → Tendsto (fun m : ℕ => n.factorial * R m / m ^ n) atTop (𝓝 b)) := by
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = b - a * n / 2 := ⟨_, rfl⟩
  obtain ⟨P, w799076⟩ : ∃ P : ℕ → ℝ, P = fun m : ℕ =>
      a * (m : ℝ) ^ (n + 1) / (n + 1).factorial + β * (m : ℝ) ^ n / n.factorial := ⟨_, rfl⟩
  have hf1 : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
  have w029106 : (n.factorial : ℝ) ≠ 0 := by positivity
  have hP : ∀ m : ℕ, (fwdDiff 1)^[n] P m = m * a + b := by
    intro m
    have w676923 : P = fun j : ℕ => (((a / (n + 1).factorial) • fun r : ℝ => r ^ (n + 1)) +
        ((β / n.factorial) • fun r : ℝ => r ^ n)) (j : ℝ) := by
      funext j
      simp only [w799076, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [w676923, w384460, fwdDiff_iter_add, fwdDiff_iter_const_smul,
      fwdDiff_iter_const_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, w708488,
      fwdDiff_iter_eq_factorial, Pi.natCast_apply, smul_eq_mul, smul_eq_mul, hβ]
    field_simp
    ring
  obtain ⟨D, w134855⟩ : ∃ D : ℕ → ℝ, D = fun j => R j - P j := ⟨_, rfl⟩
  have w542852 : ∀ m, R m = P m + D m := fun m => by simp [w134855]
  have w404953 : ∀ M : ℕ, D (M + 1) = ∑ k ∈ range n, (M.choose k : ℝ) * (fwdDiff 1)^[k] D 1 := by
    intro M
    have hD : ∀ m, 1 ≤ m → (0 : ℝ) ≤ (fwdDiff 1)^[n] D m := fun m hm => by
      rw [w134855, w302784, hP, hR m hm, sub_self]
    have hD' : ∀ m, 1 ≤ m → (0 : ℝ) ≤ (fwdDiff 1)^[n] (fun j => P j - R j) m := fun m hm => by
      rw [w302784, hP, hR m hm, sub_self]
    have h1 := w289970 n D 0 hD M
    have h2 := w289970 n (fun j => P j - R j) 0 hD' M
    have h3 : ∀ k, (fwdDiff 1)^[k] (fun j => P j - R j) 1 = -(fwdDiff 1)^[k] D 1 := by
      intro k
      rw [w134855, w302784, w302784]
      ring
    simp only [h3, mul_neg, sum_neg_distrib, mul_zero, add_zero] at h1 h2
    have h4 := w542852 (M + 1)
    linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ k ∈ range n, |(fwdDiff 1)^[k] D 1| := ⟨_, rfl⟩
  have hbound : ∀ M : ℕ, |D (M + 1)| * ((M : ℝ) + 1) ≤ S * ((M : ℝ) + 1) ^ n := by
    intro M
    rw [w404953, hS, sum_mul]
    calc _ ≤ (∑ k ∈ range n, (M.choose k : ℝ) * |(fwdDiff 1)^[k] D 1|) * ((M : ℝ) + 1) := by
          gcongr
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          simp [abs_mul]
      _ = ∑ k ∈ range n, ((M.choose k : ℝ) * ((M : ℝ) + 1)) * |(fwdDiff 1)^[k] D 1| := by
          rw [sum_mul]
          congr 1 with k
          ring
      _ ≤ ∑ k ∈ range n, ((M : ℝ) + 1) ^ n * |(fwdDiff 1)^[k] D 1| := by
          gcongr with k hk
          have hk' := mem_range.mp hk
          have hc : (M.choose k : ℝ) ≤ (M : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow M k
          calc (M.choose k : ℝ) * ((M : ℝ) + 1) ≤ ((M : ℝ) + 1) ^ k * ((M : ℝ) + 1) := by
                gcongr
                exact hc.trans (pow_le_pow_left₀ (Nat.cast_nonneg M) (by linarith) k)
            _ = ((M : ℝ) + 1) ^ (k + 1) := (pow_succ _ _).symm
            _ ≤ ((M : ℝ) + 1) ^ n := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) M])
                (by omega)
      _ = _ := by
          congr 1 with k
          ring
  have hE : Tendsto (fun m : ℕ => D m / (m : ℝ) ^ n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat S)
    filter_upwards [eventually_ge_atTop 1] with m hm
    obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
    have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.cast_succ, abs_of_pos hpos,
      div_le_div_iff₀ (by positivity) hpos]
    exact hbound M
  have hinv := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  constructor
  · have hlim := ((tendsto_const_nhds (x := a)).add
      ((tendsto_const_nhds (x := ((n : ℝ) + 1) * β)).mul hinv)).add
      ((tendsto_const_nhds (x := ((n + 1).factorial : ℝ))).mul (hE.mul hinv))
    simp only [mul_zero, add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    rw [w542852 m, w799076, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · intro ha
    have hlim := (tendsto_const_nhds (x := β)).add
      ((tendsto_const_nhds (x := (n.factorial : ℝ))).mul hE)
    rw [mul_zero, add_zero, hβ, ha, zero_mul, zero_div, sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    rw [w542852 m, w799076, hβ, ha]
    field_simp
    ring

theorem w331874 : w385263 := fun n R =>
  ⟨fun a b hR => w413361 n R a b hR,
    fun h γ A M hR hA => w517385 n R h γ A M hR hA⟩

end w439130.w705092.v262492
