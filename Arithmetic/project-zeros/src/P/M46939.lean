module
public import Mathlib

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.Order.w163857

def w255656 (x y s t : ℝ≥0) : ℝ≥0 := min y t - max x s

theorem w390373 (x y s t : ℝ≥0) : w255656 x y s t = w255656 s t x y := by
  simp only [w255656, min_comm, max_comm]

theorem w764793 {x y s t : ℝ≥0} (hst : s ≤ t) :
    (w255656 x y s t : ℝ) = ((min y t - x : ℝ≥0) : ℝ) - ((min y s - x : ℝ≥0) : ℝ) := by
  simp only [w255656, NNReal.coe_sub_def, NNReal.coe_min, NNReal.coe_max]
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
  have hx := x.2
  have hs := s.2
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem w447393 {x y s t : ℝ≥0} (h : y ≤ s) : w255656 x y s t = 0 := by
  unfold w255656
  exact tsub_eq_zero_of_le ((min_le_left y t).trans (h.trans (le_max_right x s)))

theorem w044725 {u v : ℕ → ℝ≥0} (hu : Antitone u) (w573381 : Antitone v) (h0 : u 0 = v 0) {N : ℕ}
    (hN : v N = 0) (j : ℕ) :
    ∑ j' ∈ Finset.range N, w255656 (u (j + 1)) (u j) (v (j' + 1)) (v j') = u j - u (j + 1) := by
  apply NNReal.coe_injective
  rw [NNReal.coe_sum, Finset.sum_congr rfl fun j' _ => w764793 (w573381 (Nat.le_succ j')),
    Finset.sum_range_sub' (fun k => ((min (u j) (v k) - u (j + 1) : ℝ≥0) : ℝ)) N, hN, ← h0,
    min_eq_left (hu (Nat.zero_le j))]
  simp

theorem w904259 {u v : ℕ → ℝ≥0} (hu : Antitone u) (w573381 : Antitone v) (h0 : u 0 = v 0) {N : ℕ}
    (hN : u N = 0) (j' : ℕ) :
    ∑ j ∈ Finset.range N, w255656 (u (j + 1)) (u j) (v (j' + 1)) (v j') = v j' - v (j' + 1) := by
  simp only [w390373 (u _)]
  exact w044725 w573381 hu h0.symm hN j'

end w883580.Cone.Order.w163857
