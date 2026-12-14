module

public import P.M64843

@[expose] public section

namespace w920300.w842245

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

def w864094 {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (ρ : Representation ℂ G V) (σ : Representation ℂ G W) :
    (ρ.prod σ).invariants ≃ₗ[ℂ] ρ.invariants × σ.invariants where
  toFun x :=
    (⟨x.1.1, (ρ.mem_invariants _).2 fun g => by
        simpa using congrArg Prod.fst (((ρ.prod σ).mem_invariants _).1 x.2 g)⟩,
      ⟨x.1.2, (σ.mem_invariants _).2 fun g => by
        simpa using congrArg Prod.snd (((ρ.prod σ).mem_invariants _).1 x.2 g)⟩)
  invFun y := ⟨(y.1.1, y.2.1), ((ρ.prod σ).mem_invariants _).2 fun g =>
    Prod.ext (by simpa using (ρ.mem_invariants _).1 y.1.2 g)
      (by simpa using (σ.mem_invariants _).1 y.2.2 g)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem w792691 {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] {ρ : Representation ℂ G V}
    {σ : Representation ℂ G W} (f : Representation.IntertwiningMap ρ σ)
    (hf : Function.Injective f) :
    Module.finrank ℂ ρ.invariants ≤ Module.finrank ℂ σ.invariants := by
  have w428092 : ∀ x ∈ ρ.invariants, f.toLinearMap x ∈ σ.invariants := fun x hx =>
    (σ.mem_invariants _).2 fun g => by
      rw [Representation.IntertwiningMap.toLinearMap_apply, ← f.isIntertwining,
        (ρ.mem_invariants x).1 hx g]
  refine LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap.restrict w428092) ?_
  intro a b hab
  apply Subtype.ext
  apply hf
  simpa [LinearMap.restrict_apply] using congrArg Subtype.val hab

theorem w739834 {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (σ : Representation ℂ (L ≃ₐ[K] L) W) :
    w682963 (ρ.prod σ) = w682963 ρ + w682963 σ ∧
      Module.finrank ℂ (ρ.prod σ).invariants =
        Module.finrank ℂ ρ.invariants + Module.finrank ℂ σ.invariants := by
  refine ⟨funext fun g => ?_, ?_⟩
  · show LinearMap.trace ℂ (V × W) ((ρ g).prodMap (σ g)) = w682963 ρ g + w682963 σ g
    exact LinearMap.trace_prodMap' _ _
  · rw [(w864094 ρ σ).finrank_eq, Module.finrank_prod]

theorem w020089 {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (σ : Representation ℂ (L ≃ₐ[K] L) W) (e : ρ.Equiv σ) :
    w682963 ρ = w682963 σ ∧ Module.finrank ℂ ρ.invariants = Module.finrank ℂ σ.invariants := by
  refine ⟨funext fun g => ?_, le_antisymm ?_ ?_⟩
  · simp only [w682963]
    rw [← Representation.Equiv.conj_apply_self g e, LinearMap.trace_conj']
  · exact w792691 e.toIntertwiningMap e.toLinearEquiv.injective
  · exact w792691 e.symm.toIntertwiningMap e.symm.toLinearEquiv.injective

end

end w920300.w842245
