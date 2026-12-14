module
public import P.M82179

@[expose] public section

namespace w439130.v447140.v804606

open NumberField

private theorem w453348 {K : Type} [Field K] [NumberField K]
    {ι : Type} [Finite ι] (γ : ι → Kˣ)
    (hfin : (⋃ i, Function.mulSupport fun w : FinitePlace K => w (γ i : K)).Finite)
    {v : FinitePlace K} (w573381 : v ∉ hfin.toFinset) (i : ι) : v (γ i : K) = 1 := by
  by_contra h
  exact w573381 (hfin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨i, Function.mem_mulSupport.mpr h⟩))

theorem w946171 : w855915 := by
  intro K _ _ ι _ γ
  classical
  have hfin : (⋃ i, Function.mulSupport fun w : FinitePlace K => w (γ i : K)).Finite :=
    Set.finite_iUnion fun i => FinitePlace.hasFiniteMulSupport (γ i).ne_zero
  refine ⟨hfin.toFinset, fun e => ⟨Units.ne_zero _, fun v w573381 => ?_⟩⟩
  have h1 := w453348 γ hfin w573381
  simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀, h1, one_zpow,
    Finset.prod_const_one]

end w439130.v447140.v804606
