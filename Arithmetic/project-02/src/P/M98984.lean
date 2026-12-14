import P.M56780
import P.M00055
import P.M26322
import P.M15377

namespace w439130.w705092
open V.w618655 w494574.v211053

theorem w754460 : w106655 := by
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[23] G = f (f (f (f^[20] G))) := fun _ _ => rfl
  have h := Cone.w289661.w126701.w126701
  rw [w106655, w906611, three]
  exact ⟨w109543 _ (w109543 _ (w109543 _ Cone.w101212)),
    w867106 v746865.w477828 w833226 ⟨h, h.w111181 (i := 1) (by norm_num)⟩
      (w494574.w812168 _ Cone.w289661 (Cone.w894687 _ fun _ => le_rfl))⟩

theorem w642794 : w986263 := (w963095 v746865.w477828 w754460.2).1

theorem w991304 : w438518 := (w963095 v746865.w477828 w754460.2).2

end w439130.w705092
