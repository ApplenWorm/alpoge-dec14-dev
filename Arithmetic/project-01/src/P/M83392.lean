import P.M46514
import P.M01018
import P.M72321

namespace w439130.w276051.w524217

open w439130.w611278 w439130.w611278.w808686 w439130.w611278.v281166 w439130.V.w618655 w439130.w364882

def w422227 (t : ℕ) : ℕ := 2 * w610434 (w575119 w355307) t

theorem w021391 : w760517 w422227 w663125 := by
  intro g hg
  obtain ⟨h₀, h⟩ := (w013686 w791733.w949426 v074912.w138827).1 g hg
  refine ⟨h₀, fun M hM hd => ?_⟩
  obtain ⟨𝒞, hθ, hs, hS⟩ := h M hM hd
  have le : w906817 g M ≤ w422227 (g + M) := Nat.le_mul_of_pos_left _ two_pos
  exact ⟨𝒞, _, le, hθ, w888144 le hs, hS⟩

def w047943 : ℕ → ℕ → ℕ := w844262 w663125

def w067644 : ℕ → ℕ → ℕ → ℕ → ℕ := w666294 w422227 w832872 (w126701 (w126701 w832872))

theorem w849657 : w316655 w047943 w067644 :=
  have l := (w791733.w564485.2.2.2.2 _ fun _ => le_rfl).2.1
  w122694 l.2.2.2.2.1 l.2.2.1 (w791733.w151989 w791733.w564485.2.1 _ fun _ => le_rfl) w021391

theorem w148752 : w008643 :=
  w607886 (w427451 w791733.w949426 v074912.w138827)

end w439130.w276051.w524217
