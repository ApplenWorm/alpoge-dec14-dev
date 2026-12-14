module
public import P.M81852
public import P.M76717
public import P.M09254

@[expose] public section

namespace w387988

theorem w466244 (hF : w819816) :
    ∃ k₀ : ℕ, ∀ n d k y l : ℕ, w572863 n d k y l → k < k₀ := by
  obtain ⟨k₁, h₁⟩ := w220784 hF
  obtain ⟨K₃, h₃⟩ := w203133
  obtain ⟨K₂, h₂⟩ := w206247
  refine ⟨max k₁ (max K₂ K₃), fun n d k y l h => ?_⟩
  by_contra hk
  rw [not_lt] at hk
  have hH := h₁ n d k y l h (le_trans (le_max_left _ _) hk)
  obtain ⟨hn, hd, hnd, hl, hy⟩ := h
  rcases Nat.lt_or_ge l 3 with w491648 | w491648
  · obtain rfl : l = 2 := by omega
    have h2 := h₂ n d k y hn hd hnd hy hH
    have : K₂ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
    omega
  · have h3 := h₃ n d k y l ⟨hn, hd, hnd, hl, hy⟩ w491648 hH
    have : K₃ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
    omega

end w387988
