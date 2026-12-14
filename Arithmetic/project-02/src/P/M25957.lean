import P.M82316
import P.M33241
import P.M32220
import P.M18351

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem w959835 : w458646 := by
  intro hC hK w436837 hS hO hB hL L Ω F _ _ _ _ _ _ b S V hb hV f β hn hβ
  have k := hK L Ω F b S V hb hV
  have ch := w436837 L Ω F b S V hb hV f hn.full
  have w733344 := (hO L Ω F b S V hb hV f hn).2.2
  have go : V.w993481 Ω f β (S.w224517 β) := (w733344 β _ hβ).2 (Or.inr rfl)
  have slope : ∀ a, a ≠ 0 → ∑ᶠ (x) (_ : V.w056596 b f β x), x.v121985 a =
      V.v276258 Ω β a + if β ∈ S.v259673 then V.v276258 Ω (S.w224517 β) a else 0 := fun a ha => by
    rw [hS L Ω F b S V hb hV f β a hn.full hβ ha, w171112 _ _ {β, S.w224517 β} fun γ h _ => by
      simpa using (w733344 β γ hβ).1 h, Finset.filter_true_of_mem fun γ h => (w733344 β γ hβ).2 (by simpa using h)]
    split_ifs with h
    · exact Finset.sum_pair (S.w842525.1 h).symm
    · simp [S.w104225.1 h]
  have unit : ∀ s ∈ V.A Ω f, ∀ γ, V.w799124 f γ → V.ev γ s = 1 →
      s ≠ 0 ∧ V.v γ.1 s = 1 ∧ V.v γ.1 s⁻¹ ≤ 1 ∧ V.w799124 s⁻¹ γ := fun s hs γ hγ h =>
    w781289 hC hV ⟨hs.2 _, ch.reg s hs γ hγ⟩ fun hh => one_ne_zero (h.symm.trans ((w454966 hC).1 hh).2.2)
  refine ⟨by_contra fun h => ?_, fun a ha => ?_, fun y hy => ?_, slope⟩
  · have pos : ∀ γ, V.w799124 f γ → 1 ≤ V.v276258 Ω γ (f - w220534 Ω (V.ev γ f)) := fun γ hγ => by
      have h1 : V.v γ.1 (f - w220534 Ω (V.ev γ f)) = 1 := (ch.w290733 _ _).2.trans (max_eq_left (hb.v159485 _))
      rw [k.w697669 γ _ 1 (by rwa [one_smul]), one_smul]
      exact (γ.2.w428718 ((hV.w978195 h1.le).1 h1)).1 (w908525 hC hb hV ⟨ch.self.2 _, hγ⟩).2
    have h1 := slope _ (sub_ne_zero.2 (ch.w063401 (algebraMap L Ω (V.ev β f))))
    rw [w171112 _ _ ∅ fun x hx _ => absurd ⟨x, hx⟩ h, Finset.filter_empty, Finset.sum_empty] at h1
    have h2 := pos β hβ
    have h3 := pos _ go.2.1
    rw [← go.2.2 f ch.self] at h3
    simp only [w220534] at h2 h3
    split_ifs at h1 <;> omega
  · obtain ⟨s, hs, s1, hsa⟩ := hL L Ω F b S V hb hV f β hn hβ a ha
    have u := unit s hs β hβ s1
    have w425014 : V.w799124 a β := by
      simpa [u.1] using (w919850 hC hV ⟨u.2.2.1, u.2.2.2⟩ ⟨hsa.2 _, ch.reg _ hsa β hβ⟩).2
    refine ⟨w425014, fun x hx => ?_⟩
    have e1 : V.ev β (s * a) = V.ev β a := by
      unfold w815563.ev at s1 ⊢
      rw [hV.w574632 _ _ _ (hs.2 _) ha.2.1,
        β.2.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (ch.reg s hs β hβ) w425014, s1, one_mul]
    have h1 := hx.2.2 s hs
    have h2 := hx.2.2 _ hsa
    rw [e1, x.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (hs.1 x hx.2.1) (ha.1 x hx)] at h2
    have h3 := hb.w105734 h2
    rw [s1] at h1
    rw [map_mul, (hb.w548895 h1).2 one_ne_zero, one_mul] at h3
    have h4 : b ((x.val s - algebraMap L Ω 1) * x.val a) < 1 := by
      rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le h1 h3
    convert b.map_sub_lt h2 h4 using 2
    rw [map_one]; ring
  · obtain ⟨s, hs, a, ha, s1, -, r1, r2⟩ := hB L Ω F b S V hb hV f β y hn hβ hy
    have u := unit s hs β hβ s1
    have u' := unit s hs _ go.2.1 (go.2.2 s hs ▸ s1)
    refine ⟨a / s, ⟨fun x hx => ?_, by simpa [u.2.1] using ha.2 _, by simpa [u'.2.1] using ha.2 _⟩, ?_, fun h => ?_⟩
    · have h1 := (x.v385516 hC u.1 (hs.1 x hx.2.1)).1 fun h => by simpa [h, s1] using hx.2.2 s hs
      simpa [div_eq_mul_inv] using x.w058150 hC.w633397 (ha.1 x hx.2.1) (x.w981085 hC u.1 h1)
    · rw [hV.w902229 (ha.2 _) u.2.1, r1, mul_div_cancel_right₀ _ ((hV.w978195 (hs.2 _)).1 u.2.1)]
    · rw [hV.w902229 (ha.2 _) u'.2.1, r2 h, Algebra.smul_def,
        mul_div_cancel_right₀ _ ((hV.w978195 (hs.2 _)).1 u'.2.1)]

end w439130.w902588.w984841
