module
public import P.M88393
import P.M68397
import P.M88122
public import P.M06503
public import P.M78171

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.v645675
variable [w439130.v113175.v080436]
open w903466
theorem _root_.w439130.v113175.w889128 : ∀ᶠ s : Sc in w439130.v113175.v620471, w875043 s.v066965 s.lam := by
  filter_upwards [w439130.v113175.w028810 3 (w439130.v113175.w056155 (by norm_num)),
    w439130.v113175.w194841 0 (w439130.v113175.w056155 (by norm_num))] with s ht hl
  have h : s.t⁻¹ ≤ 1 / 3 := by rw [one_div]; gcongr
  have h0 : 0 < s.t⁻¹ := by positivity
  refine w247121 (by change 0 < s.t⁻¹ ^ 2; positivity) ?_ hl
  change s.t⁻¹ ^ 2 < _
  nlinarith
theorem _root_.w439130.v113175.w484879 : ∀ᶠ s : Sc in w439130.v113175.v620471, s.t⁻¹ / 2 ≤ √(v489123 s.v066965) ∧ √(v489123 s.v066965) ≤ s.t⁻¹ := by
  filter_upwards [w439130.v113175.w889128,
    w439130.v113175.w028810 1 (w439130.v113175.w056155 (by norm_num))] with s h ht
  have h0 : 0 < s.t⁻¹ := by positivity
  have e : s.v066965 = s.t⁻¹ ^ 2 := rfl
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨h0.le, e ▸ h.w433810⟩⟩
  have := h.w622578
  rw [e] at this ⊢
  nlinarith
theorem _root_.w439130.v113175.w607795 : ∀ᶠ s : Sc in w439130.v113175.v620471, 0 ≤ (1 + 3 / √s.t) * lo s.v066965 s.lam * v489123 s.v066965 ∧
    (1 + 3 / √s.t) * lo s.v066965 s.lam * v489123 s.v066965 ≤ s.lam := by
  filter_upwards [w439130.v113175.w889128,
    w439130.v113175.w028810 1 (w439130.v113175.w056155 (by norm_num)),
    w439130.v113175.w194841 0 (w439130.v113175.w056155 (by norm_num))] with s h ht hl
  have h₁ : 1 ≤ √s.t := Real.one_le_sqrt.2 ht
  have h₂ : 3 / √s.t ≤ 3 := div_le_self (by norm_num) h₁
  have h₃ : 0 ≤ lo s.v066965 s.lam := by linarith [h.w406919]
  have h₄ : 0 ≤ v489123 s.v066965 := by linarith [h.w622578, h.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √s.t) * lo s.v066965 s.lam * v489123 s.v066965 ≤ (1 + 3) * s.lam * (1 / 4) := by
        gcongr
        · exact h.lo_le
        · linarith [h.w433810, h.small]
    _ = s.lam := by ring
section w950745
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n j : ℕ} {lam η α : ℝ} (T : v298554 W n lam η)
end w950745
end w357961.w080701.v645675
