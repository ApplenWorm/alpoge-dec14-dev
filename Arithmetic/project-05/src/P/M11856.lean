module
public import P.M47958

@[expose] public section

noncomputable section
namespace w439130.w859866

open Finset

private lemma w194978 (n q : ℕ) (hq : 1 ≤ q) :
    ∃ M : ℕ, M ∣ n.factorial ∧ M.Coprime q ∧ n.factorial ≤ M * q ^ n := by
  classical
  set F := n.factorial with hF
  have hF0 : F ≠ 0 := Nat.factorial_ne_zero n
  set s := F.primeFactors
  set M := ∏ p ∈ s with ¬ p ∣ q, p ^ F.factorization p
  set Q := ∏ p ∈ s with p ∣ q, p ^ F.factorization p
  have w083861 : M * Q = F := by
    rw [mul_comm, Finset.prod_filter_mul_prod_filter_not]
    exact Nat.prod_factorization_pow_eq_self hF0
  refine ⟨M, ⟨Q, w083861.symm⟩, ?_, ?_⟩
  · refine Nat.Coprime.prod_left fun p hp => ?_
    have hp' := Finset.mem_filter.1 hp
    exact Nat.Coprime.pow_left _
      ((Nat.Prime.coprime_iff_not_dvd (Nat.prime_of_mem_primeFactors hp'.1)).2 hp'.2)
  · have hQ : Q ≤ q ^ n := by
      have h1 : Q ≤ ∏ p ∈ s with p ∣ q, p ^ n := by
        refine Finset.prod_le_prod fun p hp => ?_
        have hp' := Finset.mem_filter.1 hp
        have hpr := Nat.prime_of_mem_primeFactors hp'.1
        exact Nat.pow_le_pow_right hpr.pos
          ((Nat.factorization_factorial_le_div_pred hpr n).trans (Nat.div_le_self _ _))
      have h2 : ∏ p ∈ s with p ∣ q, p ∣ q :=
        Finset.prod_primes_dvd q (fun p hp =>
          (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).prime)
          fun p hp => (Finset.mem_filter.1 hp).2
      rw [Finset.prod_pow] at h1
      exact h1.trans (Nat.pow_le_pow_left (Nat.le_of_dvd hq h2) n)
    calc F = M * Q := w083861.symm
      _ ≤ M * q ^ n := Nat.mul_le_mul_left _ hQ

private lemma w343486 {M n q : ℕ} (c : ℕ) (hM : M ∣ n.factorial) (hMq : M.Coprime q) :
    M ∣ ∏ i ∈ range n, (c + i * q) := by
  have w646646 : M ≠ 0 := fun h => Nat.factorial_ne_zero n (Nat.eq_zero_of_zero_dvd (h ▸ hM))
  have : NeZero M := ⟨w646646⟩
  set u := ZMod.unitOfCoprime q hMq.symm
  set b := ((c : ZMod M) * ((u⁻¹ : (ZMod M)ˣ) : ZMod M)).val
  have hb : ((b : ℕ) : ZMod M) * q = c := by
    have hu : ((u : (ZMod M)ˣ) : ZMod M) = q := rfl
    rw [ZMod.natCast_zmod_val, mul_assoc, ← hu, Units.inv_mul, mul_one]
  have hasc : M ∣ b.ascFactorial n := hM.trans (Nat.factorial_dvd_ascFactorial b n)
  rw [← ZMod.natCast_eq_zero_iff] at hasc ⊢
  rw [Nat.ascFactorial_eq_prod_range] at hasc
  push_cast at hasc ⊢
  have : ∏ i ∈ range n, ((c : ZMod M) + i * q) = ∏ i ∈ range n, ((q : ZMod M) * (b + i)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hb]; ring
  rw [this, Finset.prod_mul_distrib, hasc, mul_zero]

private lemma w642315 {q : ℕ} (hq : 1 ≤ q) {a : ℤ} {p : ℕ} (hp : 1 ≤ p)
    (h : (p : ℤ) ≡ a [ZMOD q]) : p = ((a - 1) % q).toNat + 1 + (p - 1) / q * q := by
  have w190203 : (0 : ℤ) < q := by exact_mod_cast hq
  have h1 : (((p - 1) % q : ℕ) : ℤ) = (a - 1) % q := by
    push_cast [Nat.cast_sub hp]
    exact Int.ModEq.sub_right 1 h
  have h2 : (p - 1) % q = ((a - 1) % q).toNat := by
    have := Int.emod_nonneg (a - 1) w190203.ne'
    omega
  have h3 := Nat.div_add_mod (p - 1) q
  rw [h2, mul_comm] at h3
  generalize (p - 1) / q * q = k at *
  omega

private lemma w781829 : Real.log 4 ≤ 2 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  rw [h]; norm_num at this ⊢; linarith

theorem w801916 : w729921 := by
  intro q a X hq
  classical
  set S := (range (X + 1)).filter (fun p : ℕ => p.Prime ∧ ((p : ℕ) : ℤ) ≡ a [ZMOD q])
  set N := X / q + 1 with hN
  set c := ((a - 1) % q).toNat + 1
  set P := ∏ i ∈ range N, (c + i * q)
  obtain ⟨M, w269173, hMq, w630093⟩ := w194978 N q hq
  have w190203 : (0 : ℤ) < q := by exact_mod_cast hq
  have w173639 : c ≤ q := by
    have := Int.emod_lt_of_pos (a - 1) w190203
    have := Int.emod_nonneg (a - 1) w190203.ne'
    omega
  have w094430 : 0 < P := Finset.prod_pos fun i _ => by omega
  have w704251 : P ≤ (q * N) ^ N := by
    calc P ≤ ∏ _i ∈ range N, (q * N) := by
          refine Finset.prod_le_prod fun i hi => ?_
          have hi' : i + 1 ≤ N := Finset.mem_range.1 hi
          calc c + i * q ≤ (i + 1) * q := by rw [add_mul, one_mul]; omega
            _ ≤ N * q := Nat.mul_le_mul_right _ hi'
            _ = q * N := mul_comm _ _
      _ = (q * N) ^ N := by rw [Finset.prod_const, Finset.card_range]
  set R := ∏ p ∈ S with N < p, p with hR
  set R' := ∏ p ∈ S with ¬ N < p, p with hR'
  have w586463 : R ∣ P := by
    refine Finset.prod_primes_dvd P
      (fun p hp => (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2.1.prime) fun p hp => ?_
    obtain ⟨hpX, hpr, w245098⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 hp).1
    have w470775 : p ≤ X := Nat.lt_succ_iff.1 (Finset.mem_range.1 hpX)
    have hrep := w642315 hq hpr.one_le w245098
    have hi : (p - 1) / q < N := by
      have := Nat.div_le_div_right (c := q) (Nat.sub_le_of_le_add (a := p) (by omega : p ≤ X + 1))
      omega
    rw [hrep]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hi)
  have w253493 : R.Coprime M := by
    refine Nat.Coprime.prod_left fun p hp => ?_
    have w291740 := (Finset.mem_filter.1 hp).2
    have hpr := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2.1
    refine Nat.Coprime.coprime_dvd_right w269173 ((Nat.Prime.coprime_iff_not_dvd hpr).2 ?_)
    rw [hpr.dvd_factorial]; omega
  have w078012 : R * M ≤ P :=
    Nat.le_of_dvd w094430 (w253493.mul_dvd_of_dvd_of_dvd w586463 (w343486 c w269173 hMq))
  have w892825 : R' ≤ 4 ^ N := by
    refine le_trans ?_ (primorial_le_four_pow N)
    refine Nat.le_of_dvd (primorial_pos N) (Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_)
    have w291740 := (Finset.mem_filter.1 hp).2
    have hpr := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2.1
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hpr⟩
  have w083233 : R * N.factorial ≤ (q * N) ^ N * q ^ N :=
    calc R * N.factorial ≤ R * (M * q ^ N) := Nat.mul_le_mul_left _ w630093
      _ = R * M * q ^ N := by ring
      _ ≤ P * q ^ N := Nat.mul_le_mul_right _ w078012
      _ ≤ (q * N) ^ N * q ^ N := Nat.mul_le_mul_right _ w704251
  have w255358 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hF : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have w359636 : (R : ℝ) ≤ (q : ℝ) ^ N * (q : ℝ) ^ N * Real.exp N := by
    have w354342 : (N : ℝ) ^ N / N.factorial ≤ Real.exp N := Real.pow_div_factorial_le_exp (N : ℝ) (by positivity) N
    have hcast : (R : ℝ) * N.factorial ≤ ((q : ℝ) * N) ^ N * (q : ℝ) ^ N := by exact_mod_cast w083233
    have w419551 : (0 : ℝ) ≤ (q : ℝ) ^ N * (q : ℝ) ^ N := by positivity
    calc (R : ℝ) ≤ (q : ℝ) ^ N * (q : ℝ) ^ N * ((N : ℝ) ^ N / N.factorial) := by
          rw [← mul_div_assoc, le_div_iff₀ hF]
          rw [mul_pow] at hcast
          linarith
      _ ≤ (q : ℝ) ^ N * (q : ℝ) ^ N * Real.exp N := mul_le_mul_of_nonneg_left w354342 w419551
  have w728137 : (∏ p ∈ S, (p : ℝ)) = (R : ℝ) * R' := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => N < p)]
    push_cast [hR, hR']
    rfl
  have w923905 : (∏ p ∈ S, (p : ℝ)) ≤ (q : ℝ) ^ N * (q : ℝ) ^ N * Real.exp N * 4 ^ N := by
    rw [w728137]
    have : (R' : ℝ) ≤ 4 ^ N := by exact_mod_cast w892825
    exact mul_le_mul w359636 this (by positivity) (by positivity)
  have hpos : (0 : ℝ) < ∏ p ∈ S, (p : ℝ) :=
    Finset.prod_pos fun p hp => by
      have := (Finset.mem_filter.1 hp).2.1.pos
      exact_mod_cast this
  have hsum : ∑ p ∈ S, Real.log p ≤ N * (2 * Real.log q + 1 + Real.log 4) := by
    rw [← Real.log_prod fun p hp => Nat.cast_ne_zero.2 (Finset.mem_filter.1 hp).2.1.ne_zero]
    refine (Real.log_le_log hpos w923905).trans (le_of_eq ?_)
    have hq' : (0 : ℝ) < q := by linarith
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    rw [Real.log_exp]
    ring
  have w729679 : (N : ℝ) ≤ (X : ℝ) / q + 1 := by
    rw [hN]; push_cast
    linarith [Nat.cast_div_le (α := ℝ) (m := X) (n := q)]
  have w463900 : 0 ≤ 2 * Real.log q + 3 := by linarith [Real.log_nonneg w255358]
  calc ∑ p ∈ S, Real.log p ≤ N * (2 * Real.log q + 1 + Real.log 4) := hsum
    _ ≤ N * (2 * Real.log q + 3) := by
        have := w781829
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ ((X : ℝ) / q + 1) * (2 * Real.log q + 3) := mul_le_mul_of_nonneg_right w729679 w463900

end w439130.w859866
