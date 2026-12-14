import P.M83051
import P.M32220

namespace w439130.w902588

theorem w085369 : w671182 := by
  intro w512847 hM hA hC hR k F _ _ _ _ a ha
  by_contra w713276
  push_neg at w713276
  have ha0 : a ≠ 0 := fun h => w713276 0 (by simp [h])
  have hinv : ∀ c : k, a⁻¹ ≠ algebraMap k F c := by
    intro c hc
    apply w713276 c⁻¹
    rw [map_inv₀, ← hc, inv_inv]
  obtain ⟨P, hP⟩ := w512847 k F a⁻¹ hinv
  rw [P.w926864 hM ha0] at hP
  have := (ha P).resolve_left ha0
  omega

end w439130.w902588
