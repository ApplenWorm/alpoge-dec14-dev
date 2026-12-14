import Mathlib
import P.M78230

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.S

theorem w658120 (a b k : ℕ∞) (c : ℕ) (h1 : ¬ ((c : ℕ∞) + 1 ≤ a + b))
    (h2 : k ≤ a + b + 2 * (c : ℕ∞)) : k ≤ 3 * (c : ℕ∞) := by
  have h3 : a + b ≤ (c : ℕ∞) :=
    (ENat.lt_add_one_iff (by simp)).mp (lt_of_not_ge h1)
  calc k ≤ a + b + 2 * (c : ℕ∞) := h2
    _ ≤ (c : ℕ∞) + 2 * (c : ℕ∞) := add_le_add h3 le_rfl
    _ = 3 * (c : ℕ∞) := by ring

theorem w035878 : w211692.S.w817985 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w500255 _ _ _ _ _ _ _ w889736 w707896 w249623 w383785 w214926 w115471
    C F _ _ _ _ _ D hD ι _ _ t P Q R w378312 hQR w092302
  by_cases h1 : (Fintype.card ι : ℕ∞) + 1 ≤ v857391 C (Set.range t) + v857391 C (Set.range (w178212 Q R))
  · exact Or.inl h1
  · right
    obtain ⟨K, _, _, _, t', l, s, r, w878712, w047115, hrk, ht, hx⟩ :=
      w500255 C F D hD ι t P Q R w378312 hQR w092302
    have w310442 : v857391 C (Set.univ : Set K) ≤ 3 * (Fintype.card ι : ℕ∞) :=
      w658120 _ _ _ _ h1 hrk
    have w477261 := w889736 C K ι t' l s r w878712 w047115
    obtain ⟨i, k, hik, θ, hθ, hu⟩ :=
      w214926 C ι (v090231 C t' l s r) (w707896 C K ι t' l s r w878712 w047115) (w249623 C K ι t' l s r w878712 w047115 w310442)
        (w383785 C K ι t' l s r w878712 w047115 w477261)
    obtain ⟨w202639, w214097⟩ := w115471 C K ι t' l s r w878712 w047115 w477261 i k hik θ hθ hu
    refine ⟨i, k, hik, ?_, (hx i k).trans w214097⟩
    rw [← ht i k]
    exact w202639

end w211692.S
