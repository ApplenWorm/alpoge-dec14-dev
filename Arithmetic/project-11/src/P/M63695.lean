import P.M46214

open scoped BigOperators

namespace w403962.w233010.w854193
open w439130

private lemma w791665 (v r : ℕ) (w573381 : 0 < v) (hr : 0 < r) :
    1 ≤ v / ((v + r - 1) / r) ∧ v / ((v + r - 1) / r) ≤ r ∧
      (v + r - 1) / r * (v / ((v + r - 1) / r)) ≤ v ∧
      (1 - 2 / (r : ℝ)) * v - 1 ≤
        ((v / ((v + r - 1) / r) - 1 : ℕ) : ℝ) * ((v + r - 1) / r : ℕ) := by
  set q := (v + r - 1) / r with hq
  set k := v / q with hk
  have w094685 : 1 ≤ q := by
    rw [hq, Nat.le_div_iff_mul_le hr]; omega
  have hqv : q ≤ v := by
    have h1 : v - 1 ≤ r * (v - 1) := Nat.le_mul_of_pos_left _ hr
    have h2 : r * (v - 1) + r = r * v := by
      rw [← Nat.mul_succ]; congr 1; omega
    rw [hq]; apply Nat.div_le_of_le_mul
    omega
  have hrq : r * q ≤ v + r - 1 := by
    rw [hq, mul_comm]; exact Nat.div_mul_le_self _ _
  have w008990 : v ≤ r * q := by
    have := Nat.lt_mul_div_succ (v + r - 1) hr
    rw [← hq, Nat.mul_succ] at this
    omega
  have w578897 : 1 ≤ k := by
    rw [hk, Nat.le_div_iff_mul_le (by omega)]; omega
  have w370123 : k ≤ r := by
    rw [hk]; apply Nat.div_le_of_le_mul; linarith
  have w912812 : q * k ≤ v := by
    rw [hk, mul_comm]; exact Nat.div_mul_le_self _ _
  have hlt : v < q * (k + 1) := Nat.lt_mul_div_succ v (by omega)
  refine ⟨w578897, w370123, w912812, ?_⟩
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hlt' : (v : ℝ) + 1 ≤ q * (k + 1) := by exact_mod_cast hlt
  have w630936 : (r : ℝ) * q + 1 ≤ v + r := by
    have : r * q + 1 ≤ v + r := by omega
    exact_mod_cast this
  rw [Nat.cast_sub w578897, Nat.cast_one]
  have e1 : (1 - 2 / (r : ℝ)) * v - 1 = ((r - 2) * v - r) / r := by
    field_simp
  rw [e1, div_le_iff₀ hrR]
  nlinarith [mul_le_mul_of_nonneg_left hlt' hrR.le]

theorem w533247 : w475321 := by
  intro x r hx hr
  classical
  set S := x.primeFactors with hS
  set v := x.factorization with w573381
  set q : ℕ → ℕ := fun p => (v p + r - 1) / r with hq
  set k : ℕ → ℕ := fun p => v p / q p with hk
  set c : ℕ → Fin r := fun p => ⟨min (k p - 1) (r - 1), by omega⟩ with hc
  set u : Fin r → ℕ := fun e => ∏ p ∈ S with c p = e, p ^ q p with hu
  set w : ℕ := ∏ p ∈ S, p ^ (v p - q p * k p) with hw
  have hpos : ∀ p ∈ S, 0 < v p := fun p hp =>
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hp))
  have hprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have w618006 : ∀ p ∈ S, 1 ≤ k p ∧ k p ≤ r ∧ q p * k p ≤ v p ∧
      (1 - 2 / (r : ℝ)) * v p - 1 ≤ ((k p - 1 : ℕ) : ℝ) * (q p : ℝ) :=
    fun p hp => w791665 (v p) r (hpos p hp) hr
  have hcp : ∀ p ∈ S, ((c p : Fin r) : ℕ) = k p - 1 := by
    intro p hp
    obtain ⟨h1, h2, -, -⟩ := w618006 p hp
    simp only [hc]
    omega
  refine ⟨w, u, ?_, ?_, ?_⟩
  ·
    have hU : ∏ e : Fin r, u e ^ ((e : ℕ) + 1) = ∏ p ∈ S, p ^ (q p * k p) := by
      calc ∏ e : Fin r, u e ^ ((e : ℕ) + 1)
          = ∏ e : Fin r, ∏ p ∈ S with c p = e, p ^ (q p * (((c p : Fin r) : ℕ) + 1)) := by
            refine Finset.prod_congr rfl fun e _ => ?_
            rw [hu, ← Finset.prod_pow]
            refine Finset.prod_congr rfl fun p hp => ?_
            rw [(Finset.mem_filter.mp hp).2, pow_mul]
        _ = ∏ p ∈ S, p ^ (q p * (((c p : Fin r) : ℕ) + 1)) := Finset.prod_fiberwise S c _
        _ = ∏ p ∈ S, p ^ (q p * k p) := by
            refine Finset.prod_congr rfl fun p hp => ?_
            rw [hcp p hp, Nat.sub_add_cancel (w618006 p hp).1]
    rw [hU, hw, ← Finset.prod_mul_distrib]
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hx.ne']
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← pow_add, Nat.sub_add_cancel (w618006 p hp).2.2.1]
  ·
    intro e e' hee'
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun p' hp' => ?_
    have hp1 := Finset.mem_filter.mp hp
    have hp2 := Finset.mem_filter.mp hp'
    refine Nat.Coprime.pow _ _ ((Nat.coprime_primes (hprime p hp1.1) (hprime p' hp2.1)).2 ?_)
    rintro rfl
    exact hee' (hp1.2.symm.trans hp2.2)
  ·
    have w800614 : ∀ p ∈ S, (p : ℝ) ≠ 0 := fun p hp => by
      exact_mod_cast (hprime p hp).ne_zero
    have w922451 : Real.log x = ∑ p ∈ S, (v p : ℝ) * Real.log p := by
      rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
    have w418901 : Real.log (w351061.w856042 x) = ∑ p ∈ S, Real.log p := by
      rw [w351061.w856042, Nat.cast_prod, Real.log_prod w800614]
    have w225177 : ∀ e, Real.log (u e) = ∑ p ∈ S with c p = e, (q p : ℝ) * Real.log p := by
      intro e
      rw [hu, Nat.cast_prod, Real.log_prod]
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Nat.cast_pow, Real.log_pow]
      · intro p hp
        rw [Nat.cast_pow]
        exact pow_ne_zero _ (w800614 p (Finset.mem_filter.mp hp).1)
    have hsum : ∑ e : Fin r, ((e : ℕ) : ℝ) * Real.log (u e) =
        ∑ p ∈ S, ((k p - 1 : ℕ) : ℝ) * ((q p : ℝ) * Real.log p) := by
      calc ∑ e : Fin r, ((e : ℕ) : ℝ) * Real.log (u e)
          = ∑ e : Fin r, ∑ p ∈ S with c p = e,
              (((c p : Fin r) : ℕ) : ℝ) * ((q p : ℝ) * Real.log p) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [w225177, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [(Finset.mem_filter.mp hp).2]
        _ = ∑ p ∈ S, (((c p : Fin r) : ℕ) : ℝ) * ((q p : ℝ) * Real.log p) :=
            Finset.sum_fiberwise S c _
        _ = ∑ p ∈ S, ((k p - 1 : ℕ) : ℝ) * ((q p : ℝ) * Real.log p) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [hcp p hp]
    rw [hsum, w922451, w418901, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hl : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have := mul_le_mul_of_nonneg_right (w618006 p hp).2.2.2 hl
    nlinarith

end w403962.w233010.w854193
