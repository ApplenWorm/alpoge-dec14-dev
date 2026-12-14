module
public import P.M38247

@[expose] public section

namespace w387988.w007212

private lemma w515731 (p e : ℕ) (A B : ℤ) : |w996587 p e A B| ≤ 1 := by
  unfold w996587
  split_ifs <;> simp

private lemma w697484 (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : 0 < p) (e : ℕ) (A B : ℤ) :
    0 < w121017 f p e A B := by
  unfold w121017
  split_ifs <;> positivity

private lemma w431921 (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : 1 ≤ p) (e : ℕ) (A B : ℤ) :
    w121017 f p e A B ≤ (p : ℝ) ^ e := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  unfold w121017
  split_ifs
  · exact one_le_pow₀ hp'
  all_goals
    exact (div_le_self (by positivity) (one_le_pow₀ hp')).trans
      (pow_le_pow_right₀ hp' (Nat.sub_le _ _))

theorem w149855 : w612830 := by
  intro f n A B
  refine ⟨?_, fun hn => ⟨?_, ?_⟩⟩
  · rw [w824164, Finsupp.prod, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun p _ => w515731 p _ A B
  · rw [w828620, Finsupp.prod, Nat.support_factorization]
    exact Finset.prod_pos fun p hp =>
      w697484 f (Nat.prime_of_mem_primeFactors hp).pos _ A B
  · rw [w828620, Finsupp.prod, Nat.support_factorization]
    calc ∏ p ∈ n.primeFactors, w121017 f p (n.factorization p) A B
        ≤ ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p :=
          Finset.prod_le_prod₀ (fun p hp => (w697484 f
            (Nat.prime_of_mem_primeFactors hp).pos _ A B).le) fun p hp =>
            w431921 f (Nat.prime_of_mem_primeFactors hp).one_lt.le _ A B
      _ = n := by
        have h := Nat.prod_factorization_pow_eq_self (Nat.one_le_iff_ne_zero.mp hn)
        rw [Finsupp.prod, Nat.support_factorization] at h
        exact_mod_cast h

end w387988.w007212
