module

public import P.M25147

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w960171
variable {Ω : Type*} [MeasurableSpace Ω] {L : Type*} [w694147 L]

theorem w095080 (C : w420018 Ω L) {g : Ω → ℝ} (hg : Measurable g) {x : w560912 L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a) : MemLp g 2 C.ν := by
  have e : C.ν.map g = x.v008408 := by
    refine (Measure.ext_of_Ici _ _ fun a => ?_)
    rw [Measure.map_apply hg measurableSet_Ici]
    have h1 := C.w950659 {ω | a ≤ g ω} (measurableSet_le measurable_const hg)
    rw [h a, ← w560912.w212221] at h1
    have h2 : g ⁻¹' Set.Ici a = {ω | a ≤ g ω} := rfl
    rw [h2]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h1.symm
  have hm := w560912.w292617 x
  rw [← e] at hm
  exact (memLp_map_measure_iff (g := fun a : ℝ => a) aestronglyMeasurable_id hg.aemeasurable).1 hm

theorem w918359 (C : w420018 Ω L) {g : Ω → ℝ} (hg : Measurable g) {x x' : w560912 L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a ∧ C.cell {ω | a ≤ -g ω} = x'.step a) :
    ∃ f : Lp ℝ 2 C.ν, f =ᵐ[C.ν] g ∧ C.w499190 f = x ∧ C.w499190 (-f) = x' := by
  have hL := w095080 C hg fun a => (h a).1
  refine ⟨hL.toLp g, hL.coeFn_toLp, ?_, ?_⟩
  · exact w560912.ext (funext fun a => (C.w871590 _ hg hL.coeFn_toLp a).trans (h a).1)
  · have hn : (-hL.toLp g : Lp ℝ 2 C.ν) =ᵐ[C.ν] fun ω => -g ω :=
      (Lp.coeFn_neg _).trans (hL.coeFn_toLp.mono fun ω hω => by simp [hω])
    exact w560912.ext (funext fun a => (C.w871590 _ hg.neg hn a).trans (h a).2)

end w357961.w960171
