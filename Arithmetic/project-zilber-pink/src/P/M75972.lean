import P.M18392
import P.M32523

set_option autoImplicit false
noncomputable section
namespace w175273
open w581521 w892357 w228282

theorem w495463 : w539178 := by
  intro co w628036 wz ar em w097175 _ _ w557745 S sp w465623 g
  refine w143928.mono (w143928.v873474 (w143928.v873474 (w143928.v873474 (wz S g) (ar S g)) (em S g)) (w143928.v873474 (w143928.v873474 (w097175 g) (w557745 g)) (w143928.v873474 (sp g) (w465623 g)))) ?_
  rintro M M0 ⟨⟨⟨wz, ar⟩, em⟩, ⟨w097175, w557745⟩, sp, w465623⟩ r 𝔲 𝒟 h3 B
  have f : ∀ a : w529675 g M, Nonempty (w417289 S a) := fun a => by
    have b := ((S.C a.B.D).base M M0 h3).1
    obtain ⟨𝒯, m⟩ := (w097175 a.r a.𝔲 a.𝒟 h3 a.B _ _ _ b).1
    obtain ⟨ζ, z, s⟩ := sp a.r a.𝔲 a.𝒟 h3 a.B
    exact ⟨⟨𝒯, ζ, m, s, z, w557745 a.r a.𝔲 a.𝒟 h3 a.B _ _ _ b, w465623 a.r a.𝔲 a.𝒟 h3 a.B⟩⟩
  exact w628036 _ (fun a => (f a).some.v657442) ⟨r, 𝔲, 𝒟, B⟩ (co _ _ fun a => ⟨wz h3 _ a, ar h3 _ a⟩) (em h3 _ _)
end w175273
