import P.M25814
import P.M34646
import P.M15881

namespace w523715

open NumberField IntermediateField w807688 w595962

theorem w763236 {L b} (h : w929178 L b) : w548041 L b := by
  intro α _ δ d o
  have e {x} {A : w864268 ℚ⟮α⟯} : w807485 x A ↔ w595962.w807485 x A.w944370 :=
    and_congr_right' (and_congr_right' w892896)
  obtain ⟨p, q⟩ := h α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o)
    (δ.isIntegral_coe.map ℚ⟮α⟯.val.toRingHom.toIntAlgHom)
  exact ⟨fun x hx => (p x hx).elim fun A k => ⟨w893533 A, w921658.2 k.1, e.2 k.2⟩,
    fun _ good => (q _ (w921658.1 good)).imp fun _ k => ⟨k.1, e.2 k.2⟩⟩

theorem w163863 : w380746 := ⟨w595962.w163863.1, fun c =>
  (w595962.w163863.2 c).imp (fun k G b => (k G b).imp fun _ h => ⟨h.1, w763236 h.2⟩)
    fun k G => (k G).imp fun _ h => ⟨h.1, fun b => w763236 (h.2 b)⟩⟩

end w523715
