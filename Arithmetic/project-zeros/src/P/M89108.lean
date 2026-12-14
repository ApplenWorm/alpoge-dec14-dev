module

public import P.M64843

@[expose] public section

namespace w920300.w842245

noncomputable section


open NumberField IsDedekindDomain Representation

variable {G : Type} [Group G] [Fintype G]

def w055034 {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (τ : Representation ℂ G U) :
    IntertwiningMap (ρ.prod σ) τ ≃ₗ[ℂ] IntertwiningMap ρ τ × IntertwiningMap σ τ where
  toFun f := (f.comp (IntertwiningMap.inl ℂ ρ σ), f.comp (IntertwiningMap.inr ℂ ρ σ))
  map_add' f g := Prod.ext (IntertwiningMap.comp_add ..) (IntertwiningMap.comp_add ..)
  map_smul' a f := Prod.ext (IntertwiningMap.smul_comp ..) (IntertwiningMap.smul_comp ..)
  invFun p := p.1.comp (IntertwiningMap.fst ℂ ρ σ) + p.2.comp (IntertwiningMap.snd ℂ ρ σ)
  left_inv f := by
    refine IntertwiningMap.ext (LinearMap.ext fun v => ?_)
    change f (v.1, 0) + f (0, v.2) = f v
    rw [← map_add]
    simp
  right_inv p := by
    refine Prod.ext (IntertwiningMap.ext (LinearMap.ext fun v => ?_))
      (IntertwiningMap.ext (LinearMap.ext fun v => ?_))
    · change p.1 v + p.2 0 = p.1 v
      simp
    · change p.1 0 + p.2 v = p.2 v
      simp

def w833376 {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup U] [Module ℂ U] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (τ : Representation ℂ G U) (e : ρ.Equiv σ) :
    IntertwiningMap ρ τ ≃ₗ[ℂ] IntertwiningMap σ τ where
  toFun f := f.comp e.symm.toIntertwiningMap
  map_add' f g := IntertwiningMap.comp_add ..
  map_smul' a f := IntertwiningMap.smul_comp ..
  invFun f := f.comp e.toIntertwiningMap
  left_inv f := by
    refine IntertwiningMap.ext (LinearMap.ext fun v => ?_)
    change f (e.symm (e v)) = f v
    rw [Representation.Equiv.symm_apply_apply]
  right_inv f := by
    refine IntertwiningMap.ext (LinearMap.ext fun v => ?_)
    change f (e (e.symm v)) = f v
    rw [Representation.Equiv.apply_symm_apply]

theorem w885496 {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {U : Type} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (τ : Representation ℂ G U) :
    Module.finrank ℂ ((ρ.prod σ).linHom τ).invariants =
      Module.finrank ℂ (ρ.linHom τ).invariants + Module.finrank ℂ (σ.linHom τ).invariants := by
  rw [(invariantsEquivIntertwiningMap (ρ.prod σ) τ).finrank_eq,
    (invariantsEquivIntertwiningMap ρ τ).finrank_eq,
    (invariantsEquivIntertwiningMap σ τ).finrank_eq, (w055034 ρ σ τ).finrank_eq,
    Module.finrank_prod]

theorem w024137 {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {U : Type} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (τ : Representation ℂ G U) (e : ρ.Equiv σ) :
    Module.finrank ℂ (ρ.linHom τ).invariants = Module.finrank ℂ (σ.linHom τ).invariants := by
  rw [(invariantsEquivIntertwiningMap ρ τ).finrank_eq,
    (invariantsEquivIntertwiningMap σ τ).finrank_eq, (w833376 τ e).finrank_eq]

end

end w920300.w842245
