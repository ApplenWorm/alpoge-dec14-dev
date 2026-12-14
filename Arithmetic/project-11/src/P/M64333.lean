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
  have law : x.v008408 = C.ν.map g := w560912.w556583 x fun a => by
    rw [map_measureReal_apply hg measurableSet_Ici, ← h]
    exact (C.w950659 _ (hg measurableSet_Ici)).symm
  exact (law ▸ w560912.w292617 x : MemLp (fun a : ℝ => a) 2 (C.ν.map g)).comp_of_map hg.aemeasurable

theorem w918359 (C : w420018 Ω L) {g : Ω → ℝ} (hg : Measurable g) {x x' : w560912 L}
    (h : ∀ a, C.cell {ω | a ≤ g ω} = x.step a ∧ C.cell {ω | a ≤ -g ω} = x'.step a) :
    ∃ f : Lp ℝ 2 C.ν, f =ᵐ[C.ν] g ∧ C.w499190 f = x ∧ C.w499190 (-f) = x' := by
  have mem := w095080 C hg fun a => (h a).1
  refine ⟨mem.toLp g, mem.coeFn_toLp, w560912.ext (funext fun a => ?_), w560912.ext (funext fun a => ?_)⟩
  · exact (C.w871590 _ hg mem.coeFn_toLp a).trans (h a).1
  · exact (C.w871590 _ hg.neg ((Lp.coeFn_neg _).trans mem.coeFn_toLp.neg) a).trans (h a).2

end w357961.w960171
