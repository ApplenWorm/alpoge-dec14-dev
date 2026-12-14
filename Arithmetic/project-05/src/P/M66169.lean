module
public import P.M92472

@[expose] public section

namespace w439130.w409989.w451509

open w351061 w387988 w439130.w409989 Finset

namespace w751922

private lemma w048564 (m : ℕ) : w804813 m ∣ m :=
  prod_primes_dvd m (fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).prime)
    fun _ hp => Nat.dvd_of_mem_primeFactors (mem_filter.1 hp).1

private lemma w597250 : (1 : ℝ) < (1 + Real.sqrt 5) / 2 := by
  have : (1 : ℝ) < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma w014874 (w738607 : w229696) (n : ℕ) :
    ((∏ l ∈ n.primeFactors, Nat.fib (n / l) : ℕ) : ℝ) ≤
      ((1 + Real.sqrt 5) / 2) ^ ((n : ℝ) * ∑ l ∈ n.primeFactors, (1 / l : ℝ)) := by
  have hφ := w597250
  set φ := (1 + Real.sqrt 5) / 2
  have w424931 : ∀ l ∈ n.primeFactors, (Nat.fib (n / l) : ℝ) ≤ φ ^ (n / l) := fun l hl => by
    have w308160 : 0 < l := Nat.pos_of_mem_primeFactors hl
    have hle : l ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero (by rintro rfl; simp at hl))
      (Nat.dvd_of_mem_primeFactors hl)
    exact (w738607 (n / l) (Nat.div_pos hle w308160)).2
  calc ((∏ l ∈ n.primeFactors, Nat.fib (n / l) : ℕ) : ℝ)
      = ∏ l ∈ n.primeFactors, (Nat.fib (n / l) : ℝ) := by push_cast; rfl
    _ ≤ ∏ l ∈ n.primeFactors, φ ^ (n / l) :=
        prod_le_prod₀ (fun _ _ => by positivity) w424931
    _ = φ ^ (∑ l ∈ n.primeFactors, n / l) := prod_pow_eq_pow_sum _ _ _
    _ = φ ^ ((∑ l ∈ n.primeFactors, n / l : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ φ ^ ((n : ℝ) * ∑ l ∈ n.primeFactors, (1 / l : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le hφ.le
        rw [Nat.cast_sum, mul_sum]
        refine sum_le_sum fun l _ => ?_
        rw [mul_one_div]
        exact Nat.cast_div_le

private lemma w553211 (w886878 : w824480) (w738607 : w229696)
    {C : ℝ} (w821773 : 1 ≤ C) {n : ℕ} (hn : 1 ≤ n) (hno : ∀ p : ℕ, ¬ w825055 p n)
    (w462571 : ((Nat.fib n / w804813 (Nat.fib n) : ℕ) : ℝ) ≤ C * (Nat.fib n : ℝ) ^ (1 / 16 : ℝ)) :
    15 / 16 * ((n : ℝ) * Real.log ((1 + Real.sqrt 5) / 2) - Real.log 3) ≤
      (n : ℝ) * (∑ l ∈ n.primeFactors, (1 / l : ℝ)) * Real.log ((1 + Real.sqrt 5) / 2) +
        Real.log C := by
  have hφ := w597250
  set φ := (1 + Real.sqrt 5) / 2
  set S := ∑ l ∈ n.primeFactors, (1 / l : ℝ)
  set F := (Nat.fib n : ℝ)
  have w203289 : 1 ≤ F := by
    have h : 1 ≤ Nat.fib n := Nat.fib_pos.2 hn
    show (1 : ℝ) ≤ (Nat.fib n : ℝ)
    exact_mod_cast h
  have hF0 : 0 < F := by linarith
  have w819175 : 0 < C := by linarith
  have hsplit : F = (w804813 (Nat.fib n) : ℝ) *
      ((Nat.fib n / w804813 (Nat.fib n) : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (w048564 _)]
  have w076856 : (w804813 (Nat.fib n) : ℝ) ≤
      ((∏ l ∈ n.primeFactors, Nat.fib (n / l) : ℕ) : ℝ) := by
    exact_mod_cast w886878 n hn hno
  have hE : (w804813 (Nat.fib n) : ℝ) ≤ φ ^ ((n : ℝ) * S) :=
    w076856.trans (w014874 w738607 n)
  have w974735 : F ≤ φ ^ ((n : ℝ) * S) * (C * F ^ (1 / 16 : ℝ)) := by
    rw [hsplit] at w462571 ⊢
    exact mul_le_mul hE w462571 (Nat.cast_nonneg _) (by positivity)
  have w255938 : Real.log F ≤ (n : ℝ) * S * Real.log φ + Real.log C +
      1 / 16 * Real.log F := by
    have h := Real.log_le_log hF0 w974735
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul w819175.ne' (by positivity),
      Real.log_rpow (by linarith) _, Real.log_rpow hF0 _] at h
    linarith
  have w685039 : (n : ℝ) * Real.log φ ≤ Real.log 3 + Real.log F := by
    have h := Real.log_le_log (by positivity) (w738607 n hn).1
    rw [Real.log_pow, Real.log_mul (by norm_num) hF0.ne'] at h
    exact h
  linarith

private lemma w105429 : (3 / 2 : ℝ) ≤ (1 + Real.sqrt 5) / 2 := by
  have : (2 : ℝ) ≤ Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

private lemma w284994 : (1 / 3 : ℝ) ≤ Real.log ((1 + Real.sqrt 5) / 2) := by
  have hφ := w105429
  have h := Real.one_sub_inv_le_log_of_pos (x := (1 + Real.sqrt 5) / 2) (by linarith)
  have hinv : ((1 + Real.sqrt 5) / 2)⁻¹ ≤ 2 / 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  linarith

private lemma w105052 (C : ℕ) {n : ℕ} (hn : 48 * C + 101 ≤ n) :
    16 * (Real.log (max (C : ℝ) 1) + Real.log 3) ≤
      (n : ℝ) * Real.log ((1 + Real.sqrt 5) / 2) := by
  have hL := w284994
  have w819175 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have w980973 : Real.log (max (C : ℝ) 1) ≤ C := by
    have := Real.log_le_sub_one_of_pos (x := max (C : ℝ) 1) (by positivity)
    have : max (C : ℝ) 1 ≤ C + 1 := max_le (by linarith) (by linarith)
    linarith
  have w317100 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (x := (3 : ℝ)) (by norm_num)
    linarith
  have hn' : 48 * (C : ℝ) + 101 ≤ n := by exact_mod_cast hn
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end w751922

open w751922 in
theorem w883542 : w751922 := by
  intro C₀ hC₀ w886878 w725415 w738607 N hN
  set C := max (C₀ : ℝ) 1
  have w821773 : 1 ≤ C := le_max_right _ _
  have hφ := w597250
  set φ := (1 + Real.sqrt 5) / 2
  have hL : 0 < Real.log φ := Real.log_pos hφ
  set M := 48 * C₀ + 101
  set good := {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ w825055 p n}
  set w757149 := {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ (7 / 8 : ℝ) ≤ ∑ l ∈ n.primeFactors, (1 / l : ℝ)}
  set small := Set.Icc 1 M
  have w657095 : ∀ n : ℕ, M < n → (∀ p : ℕ, ¬ w825055 p n) →
      (7 / 8 : ℝ) ≤ ∑ l ∈ n.primeFactors, (1 / l : ℝ) := fun n w715728 hno => by
    have hn : 1 ≤ n := by omega
    have hb := w553211 w886878 w738607 w821773 hn hno
      ((hC₀ n hn).trans (by gcongr; exact le_max_left _ _))
    have w607361 : 16 * (Real.log C + Real.log 3) ≤ n * Real.log φ := w105052 C₀ w715728.le
    have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have w143865 : (0 : ℝ) < n := by exact_mod_cast hn
    by_contra hS
    push Not at hS
    have : (n : ℝ) * (∑ l ∈ n.primeFactors, (1 / l : ℝ)) * Real.log φ <
        n * (7 / 8) * Real.log φ := by gcongr
    nlinarith
  have hcover : Set.Icc 1 N ⊆ good ∪ w757149 ∪ small := fun n hn => by
    obtain ⟨hn1, hnN⟩ := hn
    by_cases w715728 : n ≤ M
    · exact Or.inr ⟨hn1, w715728⟩
    by_cases hg : ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ w825055 p n
    · exact Or.inl (Or.inl ⟨hn1, hnN, hg⟩)
    refine Or.inl (Or.inr ⟨hn1, hnN, w657095 n (by omega) fun p hp => ?_⟩)
    have h5 : 5 ≤ M := by omega
    by_cases hp2 : p = 2
    · subst hp2
      exact hp.2.2.2 3 (by norm_num) (by omega) (by decide)
    by_cases w729210 : p = 5
    · subst w729210
      exact hp.2.2.2 5 (by norm_num) (by omega) (by decide)
    exact hg ⟨p, hp2, w729210, hp⟩
  have hfin : (good ∪ w757149 ∪ small).Finite :=
    (((Set.finite_Iic N).subset fun n hn => hn.2.1).union
      ((Set.finite_Iic N).subset fun n hn => hn.2.1)).union (Set.finite_Icc 1 M)
  have w581741 : ∀ K : ℕ, (Set.Icc 1 K).ncard = K := fun K => by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
  have w162837 : (N : ℝ) ≤ good.ncard + w757149.ncard + M := by
    have h1 := Set.ncard_le_ncard hcover hfin
    have h2 := Set.ncard_union_le (good ∪ w757149) small
    have h3 := Set.ncard_union_le good w757149
    rw [w581741] at h1
    rw [w581741] at h2
    have h : N ≤ good.ncard + w757149.ncard + M := by omega
    exact_mod_cast h
  have w373821 : (w757149.ncard : ℝ) ≤ 16 / 21 * N := w725415 N
  have hNM : (27 * M : ℝ) ≤ N := by
    have : 27 * M ≤ N := hN
    exact_mod_cast this
  linarith

end w439130.w409989.w451509
