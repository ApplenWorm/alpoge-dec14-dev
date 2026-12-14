module

public import P.M38247

@[expose] public section

namespace w387988.w007212

private theorem w310690 (n p : ℕ) :
    (p : ℤ) ^ (6 * n.factorization p) ∣ (n : ℤ) ^ 6 := by
  have h := pow_dvd_pow_of_dvd (Nat.ordProj_dvd n p) 6
  rw [← pow_mul, mul_comm] at h
  exact_mod_cast h

theorem w657943 : w669350 := by
  intro hloc f hf n A B A' B' hA hB
  have hfac : ∀ p ∈ n.factorization.support,
      w996587 p (n.factorization p) A B = w996587 p (n.factorization p) A' B' ∧
        (w996587 p (n.factorization p) A B ≠ 0 →
          w121017 f p (n.factorization p) A B = w121017 f p (n.factorization p) A' B') :=
    fun p hp ↦ hloc f hf p (Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)) _
      A B A' B' (hA.of_dvd (w310690 n p))
      (hB.of_dvd (w310690 n p))
  refine ⟨Finsupp.prod_congr fun p hp ↦ (hfac p hp).1, fun hs ↦ ?_⟩
  unfold w824164 Finsupp.prod at hs
  exact Finsupp.prod_congr fun p hp ↦ (hfac p hp).2 (Finset.prod_ne_zero_iff.mp hs p hp)

end w387988.w007212
