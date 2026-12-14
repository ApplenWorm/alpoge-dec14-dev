module

public import P.M52468

@[expose] public section

namespace w920300.w134787

open NumberField

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K L] [IsGalois K M]
  {V : Type} [AddCommGroup V] [Module ℂ V]

namespace w334071

variable (L M) in
noncomputable def v625225 : w229611 K M →* Gal(L/K) :=
  (AlgEquiv.restrictNormalHom L).comp w580628

theorem w856892 : Function.Surjective (w580628 (K := K) (L := M)) := by
  intro σ
  refine ⟨⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun q => ?_), fun x => σ.commutes x⟩, ?_⟩
  · rw [eq_ratCast (algebraMap ℚ M) q]
    exact map_ratCast σ.toRingEquiv q
  · ext x
    rfl

theorem w879979 : Function.Surjective (v625225 (K := K) L M) := by
  intro g
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) M g
  obtain ⟨h, rfl⟩ := w856892 (K := K) (M := M) σ
  exact ⟨h, rfl⟩

theorem w851176 (h1 : Module.finrank ℂ V = 1) (φ : V →ₗ[ℂ] V) :
    LinearMap.trace ℂ V φ = LinearMap.det φ := by
  haveI : Module.Finite ℂ V := Module.finite_of_finrank_eq_succ h1
  let b := Module.finBasisOfFinrankEq ℂ V h1
  rw [LinearMap.trace_eq_matrix_trace ℂ b, ← LinearMap.det_toMatrix b, Matrix.trace_fin_one,
    Matrix.det_fin_one]

end w334071

open w334071

theorem w803524 (hI : w361007) [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(L/K) V) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ' : Representation ℂ Gal(M/ℚ) W),
      (∀ g, ρ'.character g = w701386 M ρ g) ∧
        Module.finrank ℂ ρ'.invariants = Module.finrank ℂ ρ.invariants := by
  let τ : Representation ℂ (w229611 K M) V := MonoidHom.comp ρ (v625225 L M)
  have hinv : τ.invariants = ρ.invariants := by
    ext v
    simp only [Representation.mem_invariants]
    constructor
    · intro h g
      obtain ⟨x, rfl⟩ := w879979 (K := K) (L := L) (M := M) g
      exact h x
    · intro h x
      exact h (v625225 L M x)
  obtain ⟨W, w674330, w399631, w514551, ρ', hch, hdim⟩ := hI Gal(M/ℚ) (w229611 K M) V τ
  refine ⟨W, w674330, w399631, w514551, ρ', fun g => ?_, ?_⟩
  · rw [hch]
    rfl
  · rw [hdim, hinv]

theorem w962532 [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(L/K) V)
    (h1 : Module.finrank ℂ V = 1) :
    ∃ ψ : w229611 K M →* ℂˣ, ∀ g, w701386 M ρ g = w780900 (w229611 K M) ψ g := by
  refine ⟨(Units.map (LinearMap.det : (V →ₗ[ℂ] V) →* ℂ)).comp
    ((Representation.asGroupHom ρ).comp (v625225 L M)), fun g => ?_⟩
  refine congrArg (fun F => w376962 (w229611 K M) F g) (funext fun h => ?_)
  simp only [w303974, w682963, MonoidHom.comp_apply, Units.coe_map,
    Representation.asGroupHom_apply]
  exact w851176 h1 _

end w920300.w134787
