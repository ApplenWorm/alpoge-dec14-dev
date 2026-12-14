module
public import P.M15773

@[expose] public section

namespace w439130.w843312

theorem w207925 : w243127 := by
  intro F K _ _ _ _ O O' hO w494166 hle
  refine le_antisymm hle fun x hx => ?_
  obtain ⟨c, hc⟩ := w494166.2 x hx
  have hnon : x - algebraMap F K c ∈ O.nonunits :=
    (ValuationSubring.nonunits_le_nonunits.mpr hle) (O'.mem_nonunits_iff.mpr hc)
  have hmem : x - algebraMap F K c ∈ O :=
    (O.valuation_le_one_iff _).mp (le_of_lt (O.mem_nonunits_iff.mp hnon))
  simpa using O.add_mem _ _ hmem (hO.1 c)

end w439130.w843312
