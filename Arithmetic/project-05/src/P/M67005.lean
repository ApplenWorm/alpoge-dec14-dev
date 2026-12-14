module
public import P.M10450
public import P.M51508
public import P.M60184

@[expose] public section

namespace w387988

open w351061 Polynomial

def w952632 (c : ℕ) : ℕ := max (w224401 c) (max w272719 64)

theorem w622111 : Monotone w952632 :=
  fun _ _ hab => max_le_max (w604775 hab) le_rfl

theorem w840807 : Primrec w952632 :=
  Primrec.nat_max.comp w860931 (Primrec.const _)

theorem w520098 {K : ℕ → ℕ → ℕ → ℕ} (hK : w324264 K) {n d k y l : ℕ}
    (h : w572863 n d k y l) : k < w952632 (K 30 (600 ^ 30) 1) := by
  by_contra hk
  rw [not_lt] at hk
  have hH := w604897 hK h (le_trans (le_max_left _ _) hk)
  obtain ⟨hn, hd, hnd, hl, hy⟩ := h
  rcases Nat.lt_or_ge l 3 with w491648 | w491648
  · obtain rfl : l = 2 := by omega
    have h2 := w995948        hn hd hnd hy hH
    have : w272719 ≤          k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
    omega
  · have h3 := w475286 ⟨hn, hd, hnd, hl, hy⟩ w491648 hH
    have : 64 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
    omega

end w387988
