import P.M24945

section

noncomputable section
namespace w403962.w487073
open NumberField Height Module w351061 MvPolynomial

structure v249888 (P : Pair) : Type 1 where
  B : Type
  [fintype : Fintype B]
  u : B → Fin P.n → P.K
  ne_zero : ∀ β i, u β i ≠ 0
  w258796 : ∀ β, P.w965591 (u β) ≠ 0

attribute [instance] v249888.fintype

def w313817 (P : Pair) {F : Type} [Field F] [NumberField F] (z : w439130.V.v294081 P.K F) : ℝ :=
  logHeight (fun i => z.val (P.x i)) / finrank ℚ F

namespace v249888
variable {P : Pair} (𝒰 : v249888 P)

abbrev v185394 : Type := Fin (P.M + 1) ⊕ (𝒰.B × Fin P.n) ⊕ 𝒰.B

def v343273 : 𝒰.v185394 → P.K :=
  Sum.elim P.x (Sum.elim (fun q => 𝒰.u q.1 q.2) fun β => P.w965591 (𝒰.u β))

end v249888

def w402889 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (y : Fin (M + 1) → F), y 0 = 1 →
    ∀ i, logHeight₁ (y i) ≤ logHeight y

def w472291 : Prop :=
  ∀ (F B τ : Type) [Field F] [NumberField F] [Fintype B] (j : B → F) (u : B → τ → F)
    (a : InfinitePlace F → B) (b : FinitePlace F → B),
      w439130.V.w449595 j u a b ≤ ∑ β, logHeight₁ (j β)

def w639977 : Prop :=
  ∀ (F B B' τ τ' η : Type) [Field F] [NumberField F] [Finite B] [Finite B'] [Finite τ]
    [Fintype η] (j : B → F) (u : B → τ → F) (j' : B' → F) (u' : B' → τ' → F) (y : η → F) (ψ : F)
    (N : ℕ), ψ ≠ 0 → (∀ β, j β ≠ 0) → (∀ β i, u β i ≠ 0) →
    (∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ k, w (y k) ≤ μ) → ∀ β, ∃ β',
      (∀ i', ∃ i, u' β' i' = u β i) ∧ w (ψ * j β) ≤ N * μ * w (j' β') ∧
        (IsNonarchimedean w → w (ψ * j β) ≤ μ * w (j' β'))) →
    ∀ a b, ∃ a' b', w439130.V.w449595 j u a b ≤
      w439130.V.w449595 j' u' a' b' + finrank ℚ F * (N + ∑ k, ht (y k))

def w685947 {γ σ K : Type} [CommRing K] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (e : σ → K) : Prop :=
  ∀ f : MvPolynomial σ ℤ, rename Sum.inr f ∈ I ↔ aeval e f = 0

end w403962.w487073
