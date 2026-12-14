import P.M00159
import P.M75138

set_option autoImplicit false
noncomputable section
namespace w399838.B.w891315
open w581521 w581521.v568754

theorem w131407 (n1 : w810138.F.w966260) (w570428 : w810138.F.v461021) (w705934 : w810138.F.w537396) (w595371 : w810138.F.w738794) (p2 : w810138.F.w260135) (lv : F.w249175) (w924829 : F.w311857) (w599009 : F.w997614)
    (al : w581521.w655437) (w959335 : w288750) (w899098 : v568754.w950072) (ho : w444342) (w603763 : w812411) (w357546 : w846000) (sp : w865545) (w925231 : w581521.w006228) : w645653 := fun D Γ ar => by
  have s := (v512875 n1 w570428 w705934 w595371 p2 lv w924829 w599009 al w959335 w899098 ho w603763 w357546 sp).1 w925231 D.n D.L D.y₀ Γ D.mem ar
  obtain ⟨_, θ, _, B⟩ := w925231 D 3 three_pos dvd_rfl
  obtain ⟨Λ, k⟩ := w537204 n1 w595371 p2 lv w959335 w899098 ho w603763 w357546 sp B ar
  have c : ∀ W, w810138.F.v556251 D.X (w296653 D Γ) W ↔ w810138.F.v556251 D.X (w296653 D Λ) W ∧ ∀ γ ∈ Γ, ∀ x ∈ W, v089970 γ x ∈ W := fun W => by
    rw [k.c'.cl, w415444, w341202]
  refine ⟨⟨(c _).2 ⟨k.n.empty, nofun⟩, fun Y Z y z => (c _).2 ⟨k.n.union Y Z ((c Y).1 y).1 ((c Z).1 z).1, fun γ g x u =>
    u.imp (((c Y).1 y).2 γ g x) (((c Z).1 z).2 γ g x)⟩, fun 𝒞 n h => k.n.wf 𝒞 n fun Y u => ((c Y).1 (h Y u)).1, ?_⟩, s⟩
  have b := s.2.2.1.bddAbove
  unfold w581521.v043199 w581521.w989219 at b
  rw [k.e] at b
  exact b

end w399838.B.w891315
