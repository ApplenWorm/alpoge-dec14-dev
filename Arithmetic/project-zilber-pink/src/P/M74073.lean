module
public import P.M16644
public import P.M25131
public import P.M83406

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w883580.Field
open w357961 w357961.w080701 w903466

namespace w937586
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem w695353 (y : h.W.M.F) (hy : h.w152852 y) {R c : ℝ} (hR : 0 ≤ R) (hc : 0 ≤ c)
    (hyR : w032032 y R) (w795580 : ∀ a, -h.w445346 (y.step a) ≤ c) : h.v319926 y ≤ 2 * R * c := by
  have hf : MeasureTheory.Integrable fun a => h.w445346 (y.step a) := h.w141334 hy
  have key : ∀ a, -h.w445346 (y.step a) ≤ (Set.Icc (-R) R).indicator (fun _ => c) a := by
    intro a
    by_cases ha : a ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem ha]
      exact w795580 a
    · rw [Set.indicator_of_notMem ha]
      rcases not_and_or.mp ha with h1 | h1
      · push_neg at h1
        have htop : y.step a = ⊤ := top_unique (by rw [← hyR.1]; exact y.anti h1.le)
        rw [htop, h.w415814]
        simp
      · push_neg at h1
        rw [hyR.2 a h1, h.w896942]
        simp
  have hint : MeasureTheory.Integrable ((Set.Icc (-R) R).indicator (fun _ => c)) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Icc).2
      (MeasureTheory.integrableOn_const (by simp))
  unfold v319926
  rw [← MeasureTheory.integral_neg]
  calc ∫ a, -h.w445346 (y.step a) ≤ ∫ a, (Set.Icc (-R) R).indicator (fun _ => c) a :=
        MeasureTheory.integral_mono hf.neg hint key
    _ = 2 * R * c := by
        rw [MeasureTheory.integral_indicator_const _ measurableSet_Icc]
        simp only [Real.volume_real_Icc_of_le (by linarith : -R ≤ R), smul_eq_mul]
        ring

end w937586

end w883580.Field
