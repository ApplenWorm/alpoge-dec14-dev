import P.M16746
import P.M69354
import P.M02556
set_option autoImplicit false

namespace w258468.w947626.Y
open w258468.W w258468.w838288.W

theorem w989612 (s : ℕ) : w488775 7 300 s (w586492 s) := by
  have u : w488775 7 189 s (w756626.U 9 s) := w847157 9 s
  have d : w488775 7 190 s (w756626.U 9 s * w756626.U 9 s) := .mul u u
  have a : w488775 7 193 s (2 * (w756626.U 9 s * w756626.U 9 s + 1) ^ s) := .mul .v952775 (.pow (.v639272 d) .v570375)
  have b : w488775 7 193 s (s * (w756626.U 9 s * w756626.U 9 s)) := (w488775.mul .v570375 d).mono
  have c : w488775 7 194 s (2 * s) := .mul .v952775 .v570375
  exact (w488775.v987712 (w847157 1 _) (.v639272 (.add (.add a b) c))).mono
theorem w726278 (s : ℕ) : v321794 s ≤ w199358 7 (100 ^ 3) s := by
  have a : w488775 7 900 s (w756626.U 10 (w586492 s)) := (w488775.v987712 (w847157 10 _) (w989612 s)).mono
  have b : w488775 7 900 s (w756626.U 9 (w586492 s)) := (w488775.v987712 (w847157 9 _) (w989612 s)).mono
  have c : w488775 7 901 s (w756626.U 27 (w586492 s)) := (w488775.v987712 (w847157 27 _) (w989612 s)).mono
  exact (w488775.v987712 (w847157 1 _) (.v639272 (.add c (.mul a b)))).mono

theorem w454723 (w455305 : w756626.w316072) (w296653 : w756626.w126738) (w271994 : w756626.w955294) : w258468.Y.w681509 :=
  ⟨v321794, w726278, fun _ _ _ _ _ _ _ _ _ _ S κ c h _ hq => v044035 w455305 w296653 w271994 S κ c h hq⟩
end w258468.w947626.Y
