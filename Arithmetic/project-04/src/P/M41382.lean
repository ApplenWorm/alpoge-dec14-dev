module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace Nat

private theorem w288728 (s : Finset ℕ) (hs : ∀ q ∈ s, 2 ≤ q) :
    ∏ q ∈ s, q ≤ (s.card + 1) * ∏ q ∈ s, (q - 1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have h2 : ∀ q ∈ s, 2 ≤ q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hsub : s ⊆ Finset.Ico 2 a := fun q hq => Finset.mem_Ico.2 ⟨h2 q hq, hlt q hq⟩
    have hcard : s.card + 2 ≤ a := by
      have h3 := Finset.card_le_card hsub
      rw [Nat.card_Ico] at h3
      have h4 := hs a (Finset.mem_insert_self a s)
      omega
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    calc (b + 1) * ∏ q ∈ s, q ≤ (b + 1) * ((s.card + 1) * ∏ q ∈ s, (q - 1)) :=
          Nat.mul_le_mul_left _ (ih h2)
      _ = ((b + 1) * (s.card + 1)) * ∏ q ∈ s, (q - 1) := by ring
      _ ≤ ((s.card + 1 + 1) * b) * ∏ q ∈ s, (q - 1) :=
          Nat.mul_le_mul_right _ (by
            calc (b + 1) * (s.card + 1) = (s.card + 1) * b + (s.card + 1) := by ring
              _ ≤ (s.card + 1) * b + b := Nat.add_le_add_left (by omega) _
              _ = (s.card + 1 + 1) * b := by ring)
      _ = (s.card + 1 + 1) * (b * ∏ q ∈ s, (q - 1)) := by ring
theorem w413936 (n : ℕ) : n ≤ (Nat.log 2 n + 1) * n.totient := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hprime : ∀ q ∈ n.primeFactors, 2 ≤ q := fun q hq =>
    (Nat.prime_of_mem_primeFactors hq).two_le
  have w728137 : 0 < ∏ q ∈ n.primeFactors, q :=
    Finset.prod_pos fun q hq => by have := hprime q hq; omega
  have w463900 : n.primeFactors.card ≤ Nat.log 2 n := by
    apply Nat.le_log_of_pow_le one_lt_two
    calc 2 ^ n.primeFactors.card ≤ ∏ q ∈ n.primeFactors, q :=
          Finset.pow_card_le_prod _ _ _ hprime
      _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have key : n * ∏ q ∈ n.primeFactors, q ≤
      ((n.primeFactors.card + 1) * n.totient) * ∏ q ∈ n.primeFactors, q := by
    calc n * ∏ q ∈ n.primeFactors, q
        ≤ n * ((n.primeFactors.card + 1) * ∏ q ∈ n.primeFactors, (q - 1)) :=
          Nat.mul_le_mul_left _ (w288728 _ hprime)
      _ = (n.primeFactors.card + 1) * (n * ∏ q ∈ n.primeFactors, (q - 1)) := by ring
      _ = (n.primeFactors.card + 1) * (n.totient * ∏ q ∈ n.primeFactors, q) := by
          rw [Nat.totient_mul_prod_primeFactors]
      _ = ((n.primeFactors.card + 1) * n.totient) * ∏ q ∈ n.primeFactors, q := by ring
  calc n ≤ (n.primeFactors.card + 1) * n.totient := Nat.le_of_mul_le_mul_right key w728137
    _ ≤ (Nat.log 2 n + 1) * n.totient := Nat.mul_le_mul_right _ (by omega)

end Nat
