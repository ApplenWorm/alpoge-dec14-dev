module
public import P.M04309

@[expose] public section

namespace w439130.v447140
open MvPolynomial

theorem w081826 {S : Finset ℕ} {m : ℤ}
    (h : ∀ l : ℕ, l.Prime → l ∣ m.natAbs → l ∈ S) : w832505 S m = 0 := by
  unfold w832505
  have hE : m.natAbs.primeFactors \ S = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    intro l hl
    exact h l (Nat.prime_of_mem_primeFactors hl) (Nat.dvd_of_mem_primeFactors hl)
  rw [hE, Finset.sum_empty]

theorem w783359 : w791917 := by
  intro adm C hC n d t hn hd κ hκ F hF S hS x y hxy hm w264725
  by_cases hlt : Real.log (w696871 x y) < (C n d t : ℝ) * (1 + Real.log (w859874 F))
  · exact Or.inl hlt
  · right
    have hB := hC n d t hn hd κ hκ F hF S hS x y hxy hm (not_lt.mp hlt)
    rw [w081826 w264725, zero_add] at hB
    exact hB

end w439130.v447140
