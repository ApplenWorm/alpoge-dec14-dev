import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w172144 : w826256 := by
  intro T h1 h2 h3 h4 L Ω F _ _ _ _ _ _ t₀ hB X β hg s b hb r u ξ S M P θ hθ hP hξ ho
  obtain ⟨l1, w079641⟩ := h3 L Ω F t₀ hB X β S M hP.model.pre P hP.sub
  refine h2 Ω F β.1 _ _ r ξ _ l1 fun q σ e he => ?_
  have m := fun j => (w079641 _ (he j).1).mp (he j).2
  choose Λ a1 a2 using fun j => T.val.w238191 Ω F X s b hb β.1 (e j) (he j).1
  have a3 : ∀ a j, ξ a (e j) = ∑ π, v836415 b (u a) π * Λ j π := fun a j => (hξ a _ (he j).1).trans (a2 j _)
  simp only [a3]
  refine h1 Ω β.1 s r q b u Λ θ hθ (fun j π => ?_) (fun a j => a3 a j ▸ ho _ (m j) a) q σ id
  exact_mod_cast ((a1 j π).trans_eq (h4 L Ω F t₀ hB X β hg s b hb 2 two_pos _ (he j).1)).trans
    (NNReal.coe_le_coe.mpr (m j).2.1)

end w439130.w893729.Loc
