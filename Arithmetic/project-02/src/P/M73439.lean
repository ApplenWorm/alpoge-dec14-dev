import P.M82316
import P.M33241

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem w116570 : w276543 := by
  intro hC hK w436837 L Ω F _ _ _ _ _ _ b S V hb hV X B f hT π hπ β
  have ch := w436837 L Ω F b S V hb hV f hT.full
  obtain ⟨p, hp, hA⟩ := hT.pole
  have hx : ∀ c, X.x - algebraMap Ω F c ≠ 0 := fun c h => by
    have := X.hD
    rw [sub_eq_zero.1 h] at this
    simp at this
  have hc : π.2 - π.1 ≠ 0 := sub_ne_zero.2 (Finset.mem_offDiag.1 hπ).2.2.symm
  have hbc : 0 < b (π.2 - π.1) := by simpa [pos_iff_ne_zero] using hc
  have hc' : algebraMap Ω F (π.2 - π.1) ≠ 0 := (_root_.map_ne_zero _).2 hc
  set c := π.2 - π.1 with w839225
  set h := v445051 X.x p π with hh
  have w147219 : h ∈ V.A Ω f := hA π hπ
  have w767044 : h ≠ 0 := div_ne_zero hc' (hx _)
  have hr : ∀ γ, V.w799124 f γ → V.v γ.1 h ≤ 1 ∧ V.w799124 h γ := fun γ hγ => ⟨w147219.2 _, ch.reg h w147219 γ hγ⟩
  have key : ∀ e, w739387 X.x e (e + π.2 - π.1) * h = 1 - algebraMap Ω F ((e - p π) / c) * h := fun e => by
    have : e + π.2 - π.1 - e = c := by rw [w839225]; ring
    simp only [w739387, this, hh, v445051, ← w839225, map_div₀, map_sub (algebraMap Ω F) e]
    field_simp [hx (p π)]
    ring
  have hκ : ∀ e, b (e - π.1) ≤ b c → b ((e - p π) / c) ≤ 1 := fun e he => by
    rw [map_div₀, div_le_one₀ hbc]
    simpa using b.map_sub_le he (hp.w756910 π hπ).le
  have w857745 : ∀ γ, V.w799124 f γ → ∀ e, b (e - π.1) ≤ b c → (V.w929671 γ (w739387 X.x e (e + π.2 - π.1)) ↔
      b (1 - (e - p π) / c * algebraMap L Ω (V.ev γ h)) < 1) := fun γ hγ e he => by
    have h1 := w483139 hC hV (w908525 hC hb hV (hr γ hγ)) (w573484 hC hb hV (hκ e he)).1
      (w573484 hC hb hV (hκ e he)).2
    rw [← w635502 (β := γ) hC hb hV]
    have e1 : algebraMap Ω F (1 - (e - p π) / c * algebraMap L Ω (V.ev γ h)) = w739387 X.x e (e + π.2 - π.1) * h +
        (h - w220534 Ω (V.ev γ h)) * algebraMap Ω F ((e - p π) / c) := by
      rw [key, map_sub, map_mul, map_one]; ring
    rw [e1]
    refine ⟨fun h2 => w632997 hC hV (w483139 hC hV h2 (hr γ hγ).1 (hr γ hγ).2) h1, fun h2 => ?_⟩
    have h3 : V.w929671 γ (w739387 X.x e (e + π.2 - π.1) * h) := by simpa using w168563 hC hV h2 h1
    have h4 : ¬V.w929671 γ h := fun h4 => w310949 (β := γ) hC hb hV (by
      have := w632997 hC hV h3 (w483139 hC hV h4 (w573484 hC hb hV (hκ e he)).1 (w573484 hC hb hV (hκ e he)).2)
      rw [key] at this
      simpa [mul_comm] using this)
    have h5 := w781289 hC hV (hr γ hγ) h4
    simpa [w767044] using w483139 hC hV h3 h5.2.2.1 h5.2.2.2
  have out : ∀ γ, V.w799124 f γ → (V.w929671 γ (w739387 X.x π.1 π.2)⁻¹ ↔ V.ev γ h = 0) := fun γ hγ => by
    have w450000 := key π.1
    rw [add_sub_cancel_left] at w450000
    have hd : w739387 X.x π.1 π.2 ≠ 0 := div_ne_zero (hx _) hc'
    have hk := hκ π.1 (by simp)
    have r1 : V.v γ.1 (w739387 X.x π.1 π.2 * h) ≤ 1 ∧ V.w799124 (w739387 X.x π.1 π.2 * h) γ := by
      have := w282934 hC hV (w573484 (β := γ) (c := 1) hC hb hV (by simp))
        (w919850 hC hV (w573484 (c := -((π.1 - p π) / c)) hC hb hV (by rwa [Valuation.map_neg])) (hr γ hγ))
      rw [w450000]
      simpa only [map_one, map_neg, neg_mul, ← sub_eq_add_neg] using this
    refine ⟨fun h2 => ((w454966 hC).1 ?_).2.2, fun h2 => ?_⟩
    · simpa [hd] using w483139 hC hV h2 r1.1 r1.2
    · have h3 : V.w929671 γ h := (w454966 hC).2 ⟨(hr γ hγ).1, (hr γ hγ).2, h2⟩
      have h4 : ¬V.w929671 γ (w739387 X.x π.1 π.2 * h) := fun h4 => w310949 (β := γ) hC hb hV (by
        have := w632997 hC hV h4 (w483139 hC hV h3 (w573484 hC hb hV hk).1 (w573484 hC hb hV hk).2)
        rw [w450000] at this
        simpa [mul_comm] using this)
      have h5 := w781289 hC hV r1 h4
      have := w483139 hC hV h3 h5.2.2.1 h5.2.2.2
      rwa [mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ w767044, mul_one] at this
  refine ⟨fun β' hg => ⟨?_, fun e he => ?_⟩, fun y e hy hyx w446436 heB he => ?_⟩
  · rw [out β hg.1, out β' hg.2.1, hg.2.2 h w147219]; exact id
  · rw [w857745 β hg.1 e he, w857745 β' hg.2.1 e he, hg.2.2 h w147219]; exact id
  · rw [w857745 β hy.1 e he]
    have hyh : y.v494659 0 h := w147219.1 y hy.2.1
    have e2 : h * (X.x - algebraMap Ω F (p π)) = algebraMap Ω F c := div_mul_cancel₀ _ (hx _)
    have w694113 : y.val h * (e - p π) = c := by
      have := congrArg y.val e2
      rwa [y.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 hyh
        (y.w305260 hC.w633397 hC.w252861 hyx (y.w133803 hC.w041664 _)), y.v701206 hC hyx (y.w133803 hC.w041664 _),
        y.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526, y.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526,
        w446436] at this
    have w033666 : 1 - (e - p π) / c * algebraMap L Ω (V.ev β h) =
        (y.val h - algebraMap L Ω (V.ev β h)) * ((e - p π) / c) := by
      rw [sub_mul, ← mul_div_assoc, w694113, div_self hc, mul_comm]
    rw [w033666, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (hy.2.2 h w147219) (hκ e he)

end w439130.w902588.w984841
