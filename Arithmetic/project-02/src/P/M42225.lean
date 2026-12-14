import P.M82316
import P.M33241
import P.M32220

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem w526570 : w921503 := by
  intro hC hG w436837 hAv L Ω F _ _ _ _ _ _ b S V hb hV f hf
  have ch := w436837 L Ω F b S V hb hV f hf
  obtain ⟨R, hR⟩ := ch.ring
  have key : ∀ (E : Type) [Field E] [Algebra Ω E] (w : Valuation E ℝ≥0) (ψ : F → E),
      (∀ c, w (algebraMap Ω E c) = b c) → (∀ c, ψ (algebraMap Ω F c) = algebraMap Ω E c) →
      (∀ a ∈ V.A Ω f, ∀ a' ∈ V.A Ω f, ψ (a + a') = ψ a + ψ a' ∧ ψ (a * a') = ψ a * ψ a') →
      (∀ a ∈ V.A Ω f, ∃ l : L, w (ψ a - w220534 Ω l) < 1) →
        ∃ β, V.w799124 f β ∧ ∀ a ∈ V.A Ω f, w (ψ a - w220534 Ω (V.ev β a)) < 1 := by
    intro E _ _ w ψ hw hc hψ h
    choose! φ hφ using h
    have cl : ∀ l : L, w (w220534 Ω l) ≤ 1 := fun l => by rw [hw]; exact hb.v159485 l
    have w145165 : ∀ a ∈ V.A Ω f, ∀ l : L, w (ψ a - w220534 Ω l) < 1 → φ a = l := fun a ha l h => by_contra fun w713276 => by
      have := w.map_sub_lt h (hφ a ha)
      rw [sub_sub_sub_cancel_left, ← map_sub, ← map_sub, hw, hb.const _ (sub_ne_zero.2 w713276)] at this
      exact lt_irrefl _ this
    suffices ∃ β, V.w799124 f β ∧ ∀ a ∈ V.A Ω f, V.ev β a = φ a from
      this.imp fun β h => ⟨h.1, fun a ha => by rw [h.2 a ha]; exact hφ a ha⟩
    refine hAv L Ω F b S V hb hV f φ hf (fun a ha a' ha' => ⟨w145165 _ (hR ▸ R.add_mem (x := a) (y := a')
      (hR.ge ha) (hR.ge ha')) _ ?_, w145165 _ (hR ▸ R.mul_mem (x := a) (y := a') (hR.ge ha) (hR.ge ha')) _ ?_⟩)
      fun c l h => w145165 _ (ch.const c (hb.w105734 h)) _ (by rwa [hc, ← map_sub, hw])
    · convert w.map_add_lt (hφ a ha) (hφ a' ha') using 2
      simp only [(hψ a ha a' ha').1, w220534, map_add]; ring
    · have h1 : w (ψ a') ≤ 1 := by simpa using w.map_add_le (hφ a' ha').le (cl (φ a'))
      have h2 : w ((ψ a - w220534 Ω (φ a)) * ψ a') < 1 := by
        rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (hφ a ha) h1
      have h3 : w ((ψ a' - w220534 Ω (φ a')) * w220534 Ω (φ a)) < 1 := by
        rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (hφ a' ha') (cl _)
      convert w.map_add_lt h2 h3 using 2
      simp only [(hψ a ha a' ha').2, w220534, map_mul]; ring
  refine ⟨fun x hx h => ?_, fun w hw h => ?_⟩
  · obtain ⟨β, hβ, h⟩ := key Ω b x.val (fun _ => rfl) (x.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526)
      (fun a ha a' ha' => ⟨x.v854966 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (ha.1 x hx) (ha'.1 x hx),
        x.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (ha.1 x hx) (ha'.1 x hx)⟩)
      fun a ha => hb.residue _ (ch.point a ha x hx h)
    exact ⟨β, hβ, hx, h⟩
  · by_cases h1 : ∃ l : L, w (f - w220534 Ω l) < 1
    · obtain ⟨l, hl⟩ := h1
      exact Or.inr (key F w id hw (fun _ => rfl) (fun _ _ _ _ => ⟨rfl, rfl⟩) fun a ha => (ch.val a ha w hw h).2 l hl)
    · exact Or.inl ((hf w).1 (((hG L Ω F b hb w f).1 hw).2 ⟨h, fun l hl => h1 ⟨l, hl⟩⟩))

end w439130.w902588.w984841
