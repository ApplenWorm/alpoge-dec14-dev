module
public import P.M31420

@[expose] public section

namespace w439130.v262029.v131027

open w387988 w351061 UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

def w238596 (k : ℕ) (f : ℍ → ℂ) : ℍ × ℂ → ℂ := fun x => x.2 ^ k * f x.1

noncomputable def w574761 (γ : SL(2, ℤ)) (F : ℍ × ℂ → ℂ) : ℍ × ℂ → ℂ :=
  fun x => F (γ • x.1, x.2 / (((γ 1 0 : ℤ) : ℂ) * (x.1 : ℂ) + ((γ 1 1 : ℤ) : ℂ)))

noncomputable def w022650 {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) : ι ⊕ Fin 2 → ℍ × ℂ → ℂ :=
  Sum.elim (fun i => w238596 (k i) (g i)) ![w238596 4 ModularForm.E₄, w238596 6 ModularForm.E₆]

noncomputable def w291090 {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) : Subalgebra ℂ (ℍ × ℂ → ℂ) :=
  Algebra.adjoin ℂ (Set.range (w022650 k g))

noncomputable def w196251 {ι : Type} (k : ι → ℕ) (g : ι → ℍ → ℂ) (j : ι ⊕ Fin 2) : w291090 k g :=
  ⟨w022650 k g j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

def w490982 : Prop :=
  ∀ (G : Type) [Group G] (H : Subgroup G) (B : Type) [CommRing B] [Algebra ℂ B] [MulSemiringAction G B]
    [SMulCommClass G ℂ B] (φ ψ : B →ₐ[ℂ] ℂ), H.FiniteIndex → (∀ h ∈ H, ∀ b : B, h • b = b) →
    (∀ b : B, (∀ g : G, g • b = b) → φ b = ψ b) → ∃ g : G, ∀ b, φ (g • b) = ψ b

def w604972 : Prop :=
  ∀ (w : ℕ) (f : ModularForm 𝒮ℒ w), ∃ P : MvPolynomial (Fin 2) ℂ, P.IsWeightedHomogeneous ![4, 6] w ∧
    ∀ τ, f τ = MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ] P

def w508804 : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)), 1 ≤ N →
    (∀ i (γ : SL(2, ℤ)), (g i : ℍ → ℂ) ∣[(k i : ℤ)] γ ∈
      Submodule.span ℂ {f : ℍ → ℂ | ∃ j, k j = k i ∧ f = g j}) →
    ∀ F ∈ w291090 k (fun i => g i), ∀ γ : SL(2, ℤ),
      w574761 γ F ∈ w291090 k (fun i => g i) ∧ (γ ∈ Gamma N → w574761 γ F = F)

def w183083 : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)), 1 ≤ N →
    ∀ F ∈ w291090 k (fun i => g i), (∀ γ : SL(2, ℤ), w574761 γ F = F) →
      ∃ (W : ℕ) (f : ∀ w : ℕ, ModularForm 𝒮ℒ w), ∀ x : ℍ × ℂ,
        F x = ∑ w ∈ Finset.range (W + 1), x.2 ^ w * f w x.1

def w358865 : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)), 1 ≤ N →
    ∀ F ∈ w291090 k (fun i => g i), (∀ γ : SL(2, ℤ), w574761 γ F = F) →
      F ∈ Algebra.adjoin ℂ {w238596 4 ModularForm.E₄, w238596 6 ModularForm.E₆}

def w967545 : Prop := w604972 → w183083 → w358865

def w775784 : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)) (σ : ℂ ≃+* ℂ)
    (u : Equiv.Perm ι), 1 ≤ N → (∀ i, k (u i) = k i) →
    (∀ i m, σ ((qExpansion N (g i)).coeff m) = (qExpansion N (g (u i))).coeff m) →
    ∀ P : MvPolynomial (ι ⊕ Fin 2) ℂ, MvPolynomial.aeval (w022650 k fun i => g i) P = 0 →
      MvPolynomial.aeval (w022650 k fun i => g i)
        (MvPolynomial.rename (Sum.map u id) (P.map (σ : ℂ →+* ℂ))) = 0

def w607101 : Prop :=
  ∀ (N : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (g : ∀ i, ModularForm (Gamma N) (k i)) (σ : ℂ ≃+* ℂ)
    (u : Equiv.Perm ι) (τ : ℍ) (μ : ℂ), 1 ≤ N → (∀ i, k (u i) = k i) →
    (∀ i m, σ ((qExpansion N (g i)).coeff m) = (qExpansion N (g (u i))).coeff m) →
    ∃ ψ : w291090 k (fun i => g i) →ₐ[ℂ] ℂ,
      (∀ i, ψ (w196251 k (fun i => g i) (.inl (u i))) = σ (μ ^ k i * g i τ)) ∧
      ψ (w196251 k (fun i => g i) (.inr 0)) = σ (μ ^ 4 * ModularForm.E₄ τ) ∧
      ψ (w196251 k (fun i => g i) (.inr 1)) = σ (μ ^ 6 * ModularForm.E₆ τ)

def w179520 : Prop := w775784 → w607101

def w297286 : Prop := w490982 → w508804 → w358865 → w607101 → v287046

end w439130.v262029.v131027
