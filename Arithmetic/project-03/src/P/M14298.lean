module
public import P.M74252

@[expose] public section

noncomputable section

namespace w439130.w611278

private lemma w497063 {K : Subfield ℂ} {V : Submodule K ℂ} {r : ℕ}
    (b : Module.Basis (Fin r) K V) (x : V) :
    (x : ℂ) = ∑ β, ((b.repr x β : K) : ℂ) * (b β : ℂ) := by
  calc (x : ℂ) = ((∑ β, b.repr x β • b β : V) : ℂ) := by rw [b.sum_repr x]
    _ = ∑ β, ((b.repr x β : K) : ℂ) * (b β : ℂ) := by
      rw [Submodule.coe_sum]
      exact Finset.sum_congr rfl fun β _ => rfl

private lemma w578572 {K : Subfield ℂ} {V : Submodule K ℂ} {r : ℕ}
    (b : Module.Basis (Fin r) K V) : LinearIndependent K (fun β => (b β : ℂ)) :=
  b.linearIndependent.map' V.subtype (Submodule.ker_subtype V)

theorem w147838 : w175462 := by
  intro K S ι _ a ha p hp
  classical
  let V : Submodule K ℂ := Submodule.span K (Set.range p)
  have : FiniteDimensional K V := FiniteDimensional.span_of_finite K (Set.finite_range p)
  let b := Module.finBasis K V
  have hmem : ∀ s, p s ∈ V := fun s => Submodule.subset_span ⟨s, rfl⟩
  let c : S → Fin (Module.finrank K V) → K := fun s => b.repr ⟨p s, hmem s⟩
  have w354342 : ∀ s, p s = ∑ β, (c s β : ℂ) * (b β : ℂ) := fun s =>
    w497063 b ⟨p s, hmem s⟩
  have hind := w578572 b
  have w579418 : ∀ β j, ∑ s, (c s β : ℂ) * a j s = 0 := by
    intro β j
    let μ : Fin (Module.finrank K V) → K := fun γ => ∑ s, c s γ * ⟨a j s, ha j s⟩
    have hμ : ∑ γ, μ γ • (b γ : ℂ) = 0 := by
      calc ∑ γ, μ γ • (b γ : ℂ) = ∑ γ, ∑ s, (c s γ : ℂ) * a j s * (b γ : ℂ) := by
            refine Finset.sum_congr rfl fun γ _ => ?_
            simp [μ, Subfield.smul_def, Finset.sum_mul]
        _ = ∑ s, a j s * ∑ γ, (c s γ : ℂ) * (b γ : ℂ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun γ _ => by ring
        _ = ∑ s, p s * a j s := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [w354342 s]
            ring
        _ = 0 := hp j
    have h := Fintype.linearIndependent_iff.1 hind μ hμ β
    have h' := congrArg (fun x : K => (x : ℂ)) h
    simpa [μ] using h'
  have hp_eq : p = ∑ β, (b β : ℂ) • (fun s => (c s β : ℂ)) := by
    funext s
    rw [w354342 s]
    simp [Finset.sum_apply, mul_comm]
  rw [hp_eq]
  exact Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨fun s => (c s β).2, fun j => w579418 β j⟩)

end w439130.w611278
