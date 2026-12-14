import P.M36065
import P.M85140

noncomputable section

namespace w439130.w902588.w281130

open Module
open scoped NNReal Classical

theorem w017257 : w801575 := by
  intro G K hF hR L Ω F _ _ _ _ _ _ t hB X b S M hM S' M' hM' j h1 h2 π hπ
  have hm := K.move L Ω F t hB X b S' M' hM' F j h1
  rw [show b.1.comap j.τ.toRingHom = b.1 from Valuation.ext h2] at hm
  obtain ⟨I, w674330, w399631, e, he, w845128⟩ := hF L Ω F t hB X b S M hM S' _ hm π fun i => Valuation.ext (hπ i)
  have r := hR L Ω F t hB X b S M hM S' _ hm e w845128
  refine ⟨I, w674330, w399631, ?_⟩
  rw [← he]
  refine ⟨fun β => (r β).2.1, fun x β => (r β).1 x, fun β => Eq.trans ?_ (r β).2.2, e.bijective,
    fun β f hf => ((w845128 β).2 f hf).1⟩
  exact congrArg (fun a => w553964 (M'.v _ a)) (j.σ.apply_symm_apply _).symm

end w439130.w902588.w281130
