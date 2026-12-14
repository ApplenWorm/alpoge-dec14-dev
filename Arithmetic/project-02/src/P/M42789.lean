import P.M82316
import P.M33241
import P.M32220
import P.M18351

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem w118319 : w020048 := by
  intro hC hG hK w436837 L Ω F _ _ _ _ _ _ b S V hb hV f l hf
  have k := hK L Ω F b S V hb hV
  have ch := w436837 L Ω F b S V hb hV f hf
  have sh : ∀ w, w549286 b w (f - w220534 Ω l) ↔ w549286 b w f := fun w =>
    ⟨fun h => by simpa using ((hG L Ω F b hb w _).2 h).2.2.2 1 _ (by simp) (hb.v159485 l), fun h => by
      simpa [sub_eq_add_neg] using ((hG L Ω F b hb w _).2 h).2.2.2 1 _ (by simp) (hb.v159485 (-l))⟩
  have hf' : v954533 b V.v (f - w220534 Ω l)⁻¹ := fun w => by
    rw [← hf w, ← sh]
    exact ⟨fun h => by simpa using ((hG L Ω F b hb w _).2 h).2.1, fun h => ((hG L Ω F b hb w _).2 h).2.1⟩
  have ch' := w436837 L Ω F b S V hb hV _ hf'
  have u1 : ∀ i, V.v i (f - w220534 Ω l) = 1 := fun i => ((hG L Ω F b hb _ _).2 ((sh _).2 (ch.w290733 i))).1
  have r1 : ∀ i, V.red i (f - w220534 Ω l) = V.red i f - algebraMap L _ l := fun i => by
    rw [hV.w286203 (ch.self.2 i) (by rw [hV.ext]; exact hb.v159485 l), hV.w369072]
  have w575353 : ∀ i, V.red i f - algebraMap L _ l ≠ 0 := fun i => sub_ne_zero.2 (((k.w290733 i f).1 (ch.w290733 i)).2 l)
  have p1 : ∀ β, V.w799124 (f - w220534 Ω l)⁻¹ β ↔ ¬(V.w799124 f β ∧ V.ev β f = l) := fun β => by
    unfold w815563.w799124 w815563.ev
    rw [hV.w675989 (u1 _), r1, ← w263539 hC, ← w020894 hC _ (w575353 _), not_not]
  refine ⟨hf', fun β => ⟨p1 β, ?_⟩, fun β β' h hl => ?_⟩
  · unfold w815563.w799124 w815563.ev
    rw [← w263539 hC, map_zero, sub_zero, hV.w675989 (u1 _), r1, ← w020894 hC _ (inv_ne_zero (w575353 _)), inv_inv,
      w052087 hC]
  · have hl' : V.ev β' f ≠ l := h.2.2 f ch.self ▸ hl
    refine ⟨(p1 β).2 fun hh => hl hh.2, (p1 β').2 fun hh => hl' hh.2, fun a ha => ?_⟩
    obtain ⟨n, hn⟩ := w050846 hC (sub_ne_zero.2 (ch.w063401 _)) ha.1
    have hp : ∀ i, V.v i ((f - w220534 Ω l) ^ n) ≤ 1 := fun i => by simp [u1]
    have e : ∀ γ, V.w799124 f γ → V.ev γ f ≠ l → V.ev γ (a * (f - w220534 Ω l) ^ n) = V.ev γ a * (V.ev γ f - l) ^ n :=
      fun γ h1 h2 => by
        have h3 := (w052087 hC γ.2 _ l).2 h1
        unfold w815563.ev
        rw [hV.w574632 _ _ _ (ha.2 _) (hp _), hV.w297342 (u1 _).le, r1, γ.2.v939105 hC.w633397 hC.w252861 hC.w041664
          hC.w701526 (ch'.reg a ha γ ((p1 γ).2 fun hh => h2 hh.2)) (γ.2.w433400 hC h3 n), γ.2.v855644 hC h3,
          γ.2.v701206 hC h1 (γ.2.w133803 hC.w041664 l), γ.2.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526]
    have := h.2.2 _ ⟨fun x hx => hn x ((w052087 hC x f _).2 hx), fun i => hV.w585049 (ha.2 i) (hp i)⟩
    rw [e β h.1 hl, e β' h.2.1 hl', h.2.2 f ch.self] at this
    exact mul_right_cancel₀ (pow_ne_zero _ (sub_ne_zero.2 hl')) this

end w439130.w902588.w984841
