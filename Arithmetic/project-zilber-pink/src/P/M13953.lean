module
public import P.M73159
public import P.M28661
public import P.M40893

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w883580.Field
open w357961 w357961.w080701 w357961.w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

theorem Ext.w152852.w590214 {y : h.W.M.F} (hy : h.w152852 y) : w748083 y := by
  obtain ⟨hfin, hw⟩ := hy
  have hex : ∀ U ∈ Set.range y.step, ∃ I : Finset v642603, v747052.v968609 (w127576 w142571.v818032 h.W.F I) Unit U := by
    rintro _ ⟨a, rfl⟩
    exact w885144 (hw a)
  choose! f hf using hex
  refine ⟨hfin.toFinset.biUnion f, w494930 fun t => ?_⟩
  have hm : y.step t ∈ Set.range y.step := ⟨t, rfl⟩
  exact w322504.w885135 (w345894 (Finset.subset_biUnion_of_mem f (hfin.mem_toFinset.2 hm)))
    (w322504.w872098 (hf _ hm))

end w883580.Field
