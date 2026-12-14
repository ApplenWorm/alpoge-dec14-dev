module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace w920300

open scoped Classical

open Module

variable {G : Type*} [Group G] [Fintype G]

noncomputable def w376962 (H : Subgroup G) (f : H → ℂ) (g : G) : ℂ :=
  (Nat.card H : ℂ)⁻¹ * ∑ x : G, if h : x⁻¹ * g * x ∈ H then f ⟨x⁻¹ * g * x, h⟩ else 0

noncomputable def w780900 (H : Subgroup G) (ψ : H →* ℂˣ) (g : G) : ℂ :=
  w376962 H (fun h => (ψ h : ℂ)) g

def w959766 (θ : G → ℂ) : Prop :=
  ∀ φ : G → ℂ, 0 ≤ (∑ σ : G, θ σ * ∑ τ : G, φ (σ * τ) * starRingEnd ℂ (φ τ)).re

def w984174 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V),
    ∃ (ι : Type) (_ : Fintype ι) (H : ι → Subgroup G) (ψ : ∀ i, H i →* ℂˣ) (n : ι → ℤ),
      ∀ g : G, ρ.character g = ∑ i, (n i : ℂ) * w780900 (H i) (ψ i) g

def w897420 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (θ : G → ℂ),
    w959766 θ → 0 ≤ (∑ g : G, θ g * ρ.character g).re

def w052810 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (σ g : G),
    ∑ᶠ ψ : Subgroup.zpowers σ →* ℂˣ,
        starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * w780900 (Subgroup.zpowers σ) ψ g =
      if IsConj σ g then (Nat.card (Subgroup.centralizer {σ}) : ℂ) else 0

def w986403 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G) (ψ : H →* ℂˣ) (g : G),
    ∑ j ∈ Finset.range (orderOf ψ), w780900 H (ψ ^ j) g =
      w780900 (ψ.ker.map H.subtype) 1 g

def w564749 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G) (ψ : H →* ℂˣ),
    (Nat.card G : ℂ)⁻¹ * ∑ g : G, w780900 H ψ g = if ψ = 1 then 1 else 0

def w248226 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V),
    (Nat.card G : ℂ)⁻¹ * ∑ g : G, ρ.character g = finrank ℂ ρ.invariants

def w993555 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (c : G), c * c = 1 →
    ∃ a b : ℕ, ρ.character 1 = a + b ∧ ρ.character c = a - b ∧ finrank ℂ ρ.invariants ≤ a

def w361007 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G) (W : Type) [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (τ : Representation ℂ H W),
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (ρ : Representation ℂ G V),
      (∀ g : G, ρ.character g = w376962 H τ.character g) ∧
        finrank ℂ ρ.invariants = finrank ℂ τ.invariants

def w550716 : Prop :=
  w984174 ∧ w897420 ∧ w052810 ∧ w986403 ∧ w564749 ∧ w248226 ∧ w993555 ∧ w361007

end w920300
