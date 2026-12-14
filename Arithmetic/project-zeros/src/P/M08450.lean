module

public import P.M64843
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace w920300.w842245

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

def v516805.w465443 {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (φ : ρ.Equiv σ) :
    Representation.IntertwiningMap ρ σ ≃ₗ[ℂ] Representation.IntertwiningMap ρ ρ where
  toFun f := φ.symm.toIntertwiningMap.comp f
  invFun g := φ.toIntertwiningMap.comp g
  map_add' f g := Representation.IntertwiningMap.add_comp ..
  map_smul' a f := Representation.IntertwiningMap.comp_smul ..
  left_inv f := Representation.IntertwiningMap.ext <| LinearMap.ext fun v => by
    simp [Representation.IntertwiningMap.comp_apply]
  right_inv g := Representation.IntertwiningMap.ext <| LinearMap.ext fun v => by
    simp [Representation.IntertwiningMap.comp_apply]

open Classical in
theorem w658958 {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (hρ : ρ.IsIrreducible) (hσ : σ.IsIrreducible) :
    Module.finrank ℂ (ρ.linHom σ).invariants = if Nonempty (ρ.Equiv σ) then 1 else 0 := by
  rw [(Representation.invariantsEquivIntertwiningMap ρ σ).finrank_eq]
  split_ifs with h
  · obtain ⟨φ⟩ := h
    rw [(v516805.w465443 φ).finrank_eq]
    exact Representation.IsIrreducible.finrank_intertwiningMap_self ρ
  · haveI : IsEmpty (ρ.Equiv σ) := not_nonempty_iff.mp h
    exact Module.finrank_zero_of_subsingleton

end

end w920300.w842245
