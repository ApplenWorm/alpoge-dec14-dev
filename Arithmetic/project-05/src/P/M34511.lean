module
public import P.M77324

@[expose] public section

namespace w387988.w703637

open Finset Real

private theorem w441656 (K : ℕ → ℕ → ℕ → ℕ) (a b : ℕ) :
    1 ≤ w912480 K a b := by
  unfold w912480 w537312 w186176
  exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)

private theorem w517592 : (1 : ℝ) / 2 < 6 / π ^ 2 := by
  have hpi := Real.pi_lt_d2
  have hpos := Real.pi_pos
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

theorem w692358 : w650893 := by
  intro w725415 K hK a N L hN w188591 w854536
  have hbound := w725415 K hK a 1 N L hN w188591 w854536
  have hN1 : 1 ≤ N := le_trans (w441656 K a 1) hN
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · subst h0
      rw [zero_pow (Nat.succ_ne_zero a)] at w188591
      omega
    · exact h0
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  by_contra w713276
  push Not at w713276
  have hempty : {m ∈ Ioc N (N + L) | Squarefree m} = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun m hm hsq => w713276 m hm hsq
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
    abs_of_pos (by positivity)] at hbound
  have hlt : (1 : ℝ) / 2 * L < 6 / π ^ 2 * L :=
    mul_lt_mul_of_pos_right w517592 hLr
  have hb : (L : ℝ) / ((1 : ℕ) + 1) = 1 / 2 * L := by norm_num; ring
  rw [hb] at hbound
  linarith

end w387988.w703637
