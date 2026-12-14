module
public import P.M28414

@[expose] public section

noncomputable section
namespace w439130.w859866
open Finset

private theorem w349268 {k d : ℕ} {n : ℤ} (hk : 1 ≤ k) (hn : n ≠ 0)
    (hd : ((d : ℕ) : ℤ) ^ k ∣ n) : d.primeFactors ⊆ n.natAbs.primeFactors := by
  have h1 : d ^ k ∣ n.natAbs := by
    rw [← Int.ofNat_dvd_left]
    exact_mod_cast hd
  have h2 : d ∣ n.natAbs := (dvd_pow_self d (by omega)).trans h1
  exact Nat.primeFactors_mono h2 (Int.natAbs_ne_zero.mpr hn)

theorem w217464 : w342585 := by
  intro k n B hk hn
  rw [← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn (fun d => d.primeFactors) ?_ ?_
  · intro d hd
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hd
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
    exact w349268 hk hn hd.2.2
  · intro d hd e he hde
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hd he
    have w625360 : d.primeFactors = e.primeFactors := hde
    rw [← Nat.prod_primeFactors_of_squarefree hd.2.1, ← Nat.prod_primeFactors_of_squarefree he.2.1, w625360]

end w439130.w859866
