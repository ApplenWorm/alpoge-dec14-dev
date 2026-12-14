module

public import P.M94837
public import P.M23038
public import P.M11892

@[expose] public section

namespace w920300.w842245

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

theorem w622504 :
    ∃ (k : ℕ) (E : Fin k → Type) (_ : ∀ j, AddCommGroup (E j)) (_ : ∀ j, Module ℂ (E j))
      (_ : ∀ j, FiniteDimensional ℂ (E j)) (σ : ∀ j, Representation ℂ G (E j)),
      (∀ j, (σ j).IsIrreducible) ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ G V), ρ.IsIrreducible → ∃ j, Nonempty (ρ.Equiv (σ j)) := by
  obtain ⟨k, E, w674330, w399631, w514551, σ, hσ, ⟨e⟩⟩ :=
    w985761 (G := G) (Representation.ofMulAction ℂ G G)
  refine ⟨k, E, w674330, w399631, w514551, σ, hσ, ?_⟩
  intro V _ _ _ ρ hρ
  obtain ⟨f, hf⟩ := w414597 ρ hρ
  refine w298805 ρ σ hρ hσ (e.toIntertwiningMap.comp f) ?_
  intro h
  apply hf
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  have h1 := congrArg
    (fun φ : Representation.IntertwiningMap ρ (w121098 σ) => e.symm (φ v)) h
  simpa [Representation.IntertwiningMap.comp_apply,
    Representation.Equiv.symm_apply_apply] using h1

end

end w920300.w842245
