module

public import P.M68782

@[expose] public section

noncomputable section

namespace w387988

open Polynomial Finset

open scoped Classical in
private lemma w326447 {f : ℤ[X]} {k : ℕ}
    (hfin : {m : ℤ | w074685 k (f.eval m)}.Finite) (N H : ℕ) :
    w240557 f k N H ≤ hfin.toFinset.card := by
  unfold w240557
  apply Finset.card_le_card
  intro m hm
  rw [Finset.mem_filter] at hm
  simpa using hm.2

theorem w348081 : w816085 := by
  intro w968821 hpos f hf k hk hloc
  have hc : 0 < w378734 f k := (hpos f hf k hk).2 hloc
  by_contra hinf
  have hfin : {m : ℤ | w074685 k (f.eval m)}.Finite := Set.not_infinite.mp hinf
  obtain ⟨N₀, hN₀⟩ := w968821 f hf k hk 1 one_pos (w378734 f k / 2) (half_pos hc)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * (hfin.toFinset.card : ℝ) / w378734 f k)
  set N := max N₀ M with hN
  have hbound := hN₀ N N (le_max_left _ _) (by rw [Real.rpow_one]) le_rfl
  have w725415 : (w240557 f k N N : ℝ) ≤ hfin.toFinset.card := by
    exact_mod_cast w326447 hfin N N
  have hMN : (M : ℝ) ≤ N := by exact_mod_cast le_max_right N₀ M
  have w800715 := (abs_le.mp hbound).1
  rw [div_lt_iff₀ hc] at hM
  nlinarith

end w387988
