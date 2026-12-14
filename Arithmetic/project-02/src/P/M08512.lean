import P.M20203
import P.M49711
import P.M32220

namespace w439130.w902588.v349236

open Module
open scoped NNReal Classical

private theorem v957874 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hR : w476863 L t) (b : w267866 L t) {c : Ω}
    (hc : c ≠ 0) (ξ : Ω) : ∀ᶠ l in Filter.cofinite, b.1 (algebraMap L Ω l * c - ξ) = max (b.1 c) (b.1 ξ) := by
  rcases le_or_gt (b.1 ξ) (b.1 c) with h | h
  · obtain ⟨l₀, h₀⟩ := hR.residue b (ξ / c) (by rw [map_div₀]; exact div_le_one_of_le₀ h zero_le)
    filter_upwards [Filter.eventually_cofinite_ne l₀] with l hl
    have e : algebraMap L Ω l * c - ξ = c * (algebraMap L Ω (l - l₀) - (ξ / c - algebraMap L Ω l₀)) := by
      rw [map_sub]
      field_simp
      ring
    have h1 := b.v328374 (sub_ne_zero.2 hl)
    rw [e, map_mul, Valuation.map_sub_eq_of_lt_left _ (h₀.trans_eq h1.symm), h1, mul_one, max_eq_left h]
  · refine Filter.Eventually.of_forall fun l => ?_
    rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right]
    rw [map_mul]
    exact (mul_le_of_le_one_left' (b.v179990 l)).trans_lt h

theorem w715603 : w502453 := by
  intro G _ hF hV hC L Ω F _ _ _ _ _ _ t hB X b S M hM β c hc hmid
  have cl := G.w482450
  have := hB.v951725
  obtain ⟨P, hP, h⟩ := hC L Ω F t hB X b S M hM β c hc hmid
  have w427383 : ∀ l e, (P l).val (algebraMap Ω F e) = e := fun l e =>
    (P l).w154774 cl.w633397 cl.w252861 cl.w041664 cl.w701526 e
  have ex : ∀ a, ∃ s, ∀ᶠ l in Filter.cofinite, (P l).v494659 0 a ∧ b.1 ((P l).val a) = s := fun a => by
    by_cases ha : a = 0
    · exact ⟨0, .of_forall fun l => ⟨Or.inl ha, by rw [ha, ← map_zero (algebraMap Ω F), w427383, map_zero]⟩⟩
    · obtain ⟨s, -, hs⟩ := h a ha
      exact ⟨s, hs.mono fun l h => ⟨Or.inr h.1.ge, h.2⟩⟩
  choose μ hμ using ex
  have const : ∀ e, μ (algebraMap Ω F e) = b.1 e := fun e => by
    obtain ⟨l, -, h⟩ := (hμ (algebraMap Ω F e)).exists
    rw [← h, w427383]
  let m : Valuation F ℝ≥0 :=
    { toFun := μ
      map_zero' := by simpa using const 0
      map_one' := by simpa using const 1
      map_mul' := fun a a' => by
        obtain ⟨l, h1, h2, h3⟩ := ((hμ a).and ((hμ a').and (hμ (a * a')))).exists
        rw [← h1.2, ← h2.2, ← h3.2, (P l).v939105 cl.w633397 cl.w252861 cl.w041664 cl.w701526 h1.1 h2.1, map_mul]
      map_add_le_max' := fun a a' => by
        obtain ⟨l, h1, h2, h3⟩ := ((hμ a).and ((hμ a').and (hμ (a + a')))).exists
        change μ (a + a') ≤ max (μ a) (μ a')
        rw [← h1.2, ← h2.2, ← h3.2, (P l).v854966 cl.w633397 cl.w252861 cl.w041664 cl.w701526 h1.1 h2.1]
        exact Valuation.map_add _ _ _ }
  have hm : M.w655218 b.1 β c m := by
    refine ⟨fun e => ⟨const e, ?_⟩, fun a ha => ?_⟩
    · obtain ⟨l, h1, h2, hl⟩ := ((hμ (M.par β / algebraMap Ω F c - algebraMap Ω F e)).and
        ((v957874 (G.w246212.mean L Ω t hB) b one_ne_zero e).and (Filter.eventually_cofinite_ne 0))).exists
      have h3 := (hM.par β).1.1 _ (hP l hl).1
      have h4 : algebraMap Ω F c ≠ 0 := by simpa using hc
      have h5 := cl.w041664 Ω F (P l) c hc
      have w911673 : (P l).v494659 0 (M.par β / algebraMap Ω F c) := by
        simpa [div_eq_mul_inv] using (P l).w058150 cl.w633397 h3 ((P l).w981085 cl h4 h5)
      change μ _ = _
      rw [← h1.2, (P l).v701206 cl w911673 ((P l).w133803 cl.w041664 e), (P l).v834441 cl h3 h4 h5, (hP l hl).2, w427383, w427383,
        mul_div_cancel_right₀ _ hc]
      simpa using h2
    · obtain ⟨l, h1, hl⟩ := ((hμ a).and (Filter.eventually_cofinite_ne 0)).exists
      have h2 := ((hV L Ω F t hB X b S M hM β).2 a ha).2 _ (hP l hl).1
      change μ a ≤ 1
      rw [← h1.2, ← sub_add_cancel ((P l).val a) (algebraMap L Ω (β.2.val (M.red β.1 a)))]
      exact Valuation.map_add_le _ h2.le (b.v179990 _)
  refine ⟨m, hm, fun c' m' hc' hm' => Valuation.ext fun a => ?_⟩
  by_cases ha : a = 0
  · rw [ha, map_zero, map_zero]
  have hc0 : c' ≠ 0 := fun h => hc (by simpa [h] using hc'.symm)
  have line : ∀ ξ, m' (M.par β - algebraMap Ω F ξ) = m (M.par β - algebraMap Ω F ξ) := fun ξ => by
    rw [hm.1.w576592 hc, hm'.1.w576592 hc0, hc']
  have par : m' (M.par β) = m (M.par β) := by simpa using line 0
  obtain ⟨e, k, n, u, -, -, -, hu, rfl, -⟩ := hF L Ω F t hB X b S M hM β a ha
  simp only [hm.1.w567911, hm'.1.w567911, map_mul, Finsupp.prod, map_prod, map_zpow₀, line, par,
    hu.w864849 cl m hm.2, hu.w864849 cl m' hm'.2]

end w439130.w902588.v349236
