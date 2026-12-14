module

public import P.M41277

@[expose] public section

namespace w920300

open scoped Classical

open Module


def w965868 {G : Type*} [Group G] [Fintype G] (f : G → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (H : ι → Subgroup G) (ψ : ∀ i, H i →* ℂˣ) (n : ι → ℤ),
    ∀ g : G, f g = ∑ i, (n i : ℂ) * w780900 (H i) (ψ i) g

def w247239 (H : Type*) [Group H] : Prop :=
  ∃ (p : ℕ) (C : Subgroup H), p.Prime ∧ IsCyclic C ∧ C.Normal ∧ (Nat.card C).Coprime p ∧
    ∃ k : ℕ, C.index = p ^ k

def w301290 {H W : Type*} [Group H] [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ H W) : Prop :=
  Nontrivial W ∧ ∀ U : Submodule ℂ W, (∀ h : H, ∀ u ∈ U, τ h u ∈ U) → U = ⊥ ∨ U = ⊤

end w920300
