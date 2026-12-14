module
public import P.M62182

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma w902149 (x : ℤ) (p : ℕ) :
    ∃ k : ℕ, (if (p : ℤ) ∣ x then p ^ 2 else p) = p ^ k := by
  split_ifs
  · exact ⟨2, rfl⟩
  · exact ⟨1, (pow_one p).symm⟩

theorem w160841 : w321524 := by
  intro w394798 w371800 w306706 W M f a _ hE hf
  obtain ⟨-, w350689, hrec⟩ := hE
  have w440422 : a 1 ≠ 0 := by rw [w350689]; exact one_ne_zero
  unfold w445573 w537826
  refine Finset.prod_dvd_of_isRelPrime ?_ ?_
  · intro p hp q hq hpq
    obtain ⟨k, hk⟩ := w902149 W.c₄ p
    obtain ⟨l, hl⟩ := w902149 W.c₄ q
    simp only [Function.onFun]
    rw [hk, hl, ← Nat.coprime_iff_isRelPrime]
    exact Nat.coprime_pow_primes k l (Nat.mem_primeFactors.1 hp).1 (Nat.mem_primeFactors.1 hq).1 hpq
  · intro p hp
    obtain ⟨hpp, w057951, -⟩ := Nat.mem_primeFactors.1 hp
    have hdvd : (p : ℤ) ∣ W.Δ := Int.natCast_dvd.2 w057951
    have w424931 : ∀ n, a (p * n) = w083312 W p * a n := by
      intro n
      simp [hrec p n hpp, w264385, hdvd]
    have w592256 := (w394798 W p hpp).2 hdvd
    split_ifs with hc
    · simp only [hc, ↓reduceIte] at w592256
      have h0 : w083312 W p = 0 := (pow_eq_zero_iff two_ne_zero).1 w592256
      exact w306706 M p f a hpp hf w440422 fun n => by rw [w424931, h0, zero_mul]
    · exact w371800 M p f a (w083312 W p) hpp hf w440422 w424931

end w387988
