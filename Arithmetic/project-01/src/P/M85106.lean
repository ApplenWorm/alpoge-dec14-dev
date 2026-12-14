module
public import P.M60411

@[expose] public section

namespace w439130.w611278.v160468

theorem w704944 : w364247 := by
  intro O B σ _ _ _ _ _ f W hli w477261
  let coord : σ → Ω[B⁄O] →ₗ[B] B := fun i =>
    (Finsupp.lapply i).comp <| hli.repr.comp <|
      LinearMap.codRestrict _ (W • LinearMap.id) fun ω => w477261 ω
  have coord_apply (i : σ) (ω : Ω[B⁄O]) :
      coord i ω = hli.repr ⟨W • ω, w477261 ω⟩ i := rfl
  have comp_apply (i : σ) (b : B) :
      (coord i).compDer (KaehlerDifferential.D O B) b = coord i (KaehlerDifferential.D O B b) :=
    rfl
  refine ⟨⟨fun i => (coord i).compDer (KaehlerDifferential.D O B), fun i j => ?_, fun b => ?_⟩⟩
  · have hj : (⟨W • KaehlerDifferential.D O B (f j), w477261 _⟩ :
        Submodule.span B (Set.range fun i => KaehlerDifferential.D O B (f i))) =
          W • ⟨_, Submodule.subset_span (Set.mem_range_self j)⟩ := rfl
    rw [comp_apply, coord_apply, hj, map_smul,
      hli.repr_eq_single j _ rfl, Finsupp.smul_apply, Finsupp.single_apply]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  · have := hli.linearCombination_repr ⟨_, w477261 (KaehlerDifferential.D O B b)⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa [comp_apply, coord_apply] using this.symm

end w439130.w611278.v160468
