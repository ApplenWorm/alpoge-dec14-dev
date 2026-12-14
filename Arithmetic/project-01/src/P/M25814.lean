import P.M39927
import P.M69118
import P.M96811

namespace w523715

open NumberField IntermediateField w807688 w595962

theorem w921658 {K : w186652} [NumberField K] {A : w864268 K} {b : ℕ} {δ : 𝓞 K} :
    A.w085875 b δ ↔ w595962.w085875 b (δ : K) A.w944370 :=
  and_congr_right' (forall_congr' fun w => ⟨fun h E u => w032898.1 (h ((v699351 E δ).1 u)), fun h u =>
    (v790910.w153490 w).elim fun E => w032898.2 (h ⟨E.p, E.e, E.above⟩ ((v699351 _ δ).2 u))⟩)

theorem w255109 {L b} (h : w686115 L b) : w380344 L b := by
  intro α _ δ d o
  have e {x} {A : w864268 ℚ⟮α⟯} : w807485 x A ↔ w595962.w807485 x A.w944370 :=
    and_congr_right' (and_congr_right' w892896)
  have c : (((2 * δ : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : v864631) = 2 * ((δ : ℚ⟮α⟯) : v864631) := rfl
  obtain ⟨p, q⟩ := h α (δ : ℚ⟮α⟯) d (δ : ℚ⟮α⟯).2 (by simpa using o)
    (δ.isIntegral_coe.map ℚ⟮α⟯.val.toRingHom.toIntAlgHom)
  rw [← c] at p q
  exact ⟨fun x hx => (p x hx).elim fun A k => ⟨w893533 A, w921658.2 k.1, e.2 k.2⟩,
    fun _ good => (q _ (w921658.1 good)).imp fun _ k => ⟨k.1, e.2 k.2⟩⟩

theorem w221865 : w631739 := fun c => (w595962.w221865 c).imp
  (fun k G b => (k G b).imp fun _ h => ⟨h.1, w255109 h.2⟩)
  fun k G => (k G).imp fun _ h => ⟨h.1, fun b => w255109 (h.2 b)⟩

end w523715
