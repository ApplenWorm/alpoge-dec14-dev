import P.M97992
import P.M90647
import P.M06266
import P.M35247
import P.M11062
import P.M67588

set_option autoImplicit false
noncomputable section
namespace w399838.M
open w581521 w581521.w397618 w581521.w243304 Matrix
variable {F : ℕ → ℕ} {S : w911996}
theorem w730469 (h : X.w876214 F S) : w876214 F S := by
  rintro D _ R rfl s k f σ x x' x'' u u'' α β fx
  obtain ⟨ζ, z, -, h⟩ := h D R k s f
  exact h σ x x' x'' u u'' α β (fx ζ (w355405 z))
theorem w658621 (g : w265480 F) (h : w248785 F S) : X.w248785 F S := fun D R s w996693 =>
  let ⟨c, l, h⟩ := h D R s w996693; ⟨c, l, D.n, s.2.1.1.trans (g.m768693 R), h⟩
theorem w145191 (w962180 : w561525.w412022 (A 20)) (g : w265480 F) (w302158 : w243879 F) (hk : w342847 F S) : w481345 (w733626 F) S := fun D C M T o m R z => by
  have := g.v157470 z.sd.1
  obtain ⟨c, cm⟩ := (w302158 D R z.sd).1
  obtain ⟨α, q, -, a, -, f, n⟩ := w962180 D _ c (w899648 z.sd) cm
  obtain ⟨γ, rfl⟩ := (o.inj.2 α).2 (w701186.w535198 a.1)
  obtain ⟨h1, h2⟩ := hk (F (F (F (F R)))) T D D o 1 M m z.w857745.up
  obtain ⟨x, e, xs⟩ := h2 c cm.1 (w763140 cm.2)
  rw [w701186.w221738] at e
  subst e
  exact ⟨(w899648 z.sd).2.1.1, z.v388347.up, x, γ, ⟨f, n⟩, xs.up, (h1 D 1 M m γ _ z.w857745.up (w999189 q (K.w349825 g (n := 3) (by decide) _)) (by rw [Matrix.mul_one, Matrix.one_mul])).up⟩

end w399838.M
