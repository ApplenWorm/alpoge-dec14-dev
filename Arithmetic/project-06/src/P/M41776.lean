module
public import P.M53298

@[expose] public section

noncomputable section
namespace w439130.V.v665907
open NumberField Height Module w351061 MvPolynomial

structure v249888 (P : Pair) : Type 1 where
  B : Type
  [fintype : Fintype B]
  u : B → Fin P.n → P.K
  ne_zero : ∀ β i, u β i ≠ 0
  w258796 : ∀ β, P.w965591 (u β) ≠ 0

attribute [instance] v249888.fintype

def v563462 (P : Pair) {F : Type} [Field F] [NumberField F] (z : v294081 P.K F) : ℝ :=
  logHeight (fun i => z.val (P.x i)) / finrank ℚ F

def w793808 {γ σ L : Type} [CommRing L] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (h : MvPolynomial (γ ⊕ σ) ℤ)
    (c : γ → L) (v : σ → L) : Prop :=
  (∀ f ∈ I, aeval (Sum.elim c v) f = 0) ∧ aeval (Sum.elim c v) h ≠ 0

def w387040 {γ σ : Type} (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (h : MvPolynomial (γ ⊕ σ) ℤ) (s : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (c : γ → L) (v : σ → L), w793808 I h c v →
    ∀ T : Fin s → σ, ¬ AlgebraicIndependent (IntermediateField.adjoin ℚ (Set.range c)) (v ∘ T)

def w685947 {γ σ K : Type} [CommRing K] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (e : σ → K) : Prop :=
  ∀ f : MvPolynomial σ ℤ, rename Sum.inr f ∈ I ↔ aeval e f = 0

namespace v249888
variable {P : Pair} (𝒰 : v249888 P)

abbrev v185394 : Type := Fin (P.M + 1) ⊕ (𝒰.B × Fin P.n) ⊕ 𝒰.B

def gen : 𝒰.v185394 → P.K := Sum.elim P.x (Sum.elim (fun q => 𝒰.u q.1 q.2) fun β => P.w965591 (𝒰.u β))

def w899219 (ε ρ : ℝ) {F : Type} [Field F] [NumberField F] (z : v294081 P.K F) : Prop :=
  1 + Real.log |(discr F : ℝ)| ≤ ρ * v563462 P z ∧ ∃ a b, ε * logHeight (fun i => z.val (P.x i)) <
    w449595 (fun β => z.val (P.w965591 (𝒰.u β))) (fun β i => z.val (𝒰.u β i)) a b

def w637907 (𝒟 : Set ℕ) (ε : ℝ) {γ : Type} (I : Ideal (MvPolynomial (γ ⊕ 𝒰.v185394) ℤ))
    (h : MvPolynomial (γ ⊕ 𝒰.v185394) ℤ) : Prop :=
  ∃ G : Finset P.K, ∀ d ∈ 𝒟, ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (z : v294081 P.K F) (c : γ → F), (∀ g ∈ G, g ∈ z.A) → (∀ j, ht (c j) ≤ ρ * v563462 P z) →
      w793808 I h c (fun i => z.val (𝒰.gen i)) → ¬ 𝒰.w899219 ε ρ z

def w456945 (𝒟 : Set ℕ) (ε : ℝ) (s : ℕ) : Prop :=
  ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.v185394) ℤ)) (h : MvPolynomial (γ ⊕ 𝒰.v185394) ℤ),
    w387040 I h s → 𝒰.w637907 𝒟 ε I h
end v249888

def w260402 : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ : Type) [Fintype τ] (y : τ → K) (E : Finset K),
  (∀ f ∈ E, f ∈ IntermediateField.adjoin ℚ (Set.range y)) → ∃ (G : Finset K) (C : ℝ), 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : v294081 K F), (∀ g ∈ G, g ∈ z.A) →
      ∀ f ∈ E, ht (z.val f) ≤ C * (1 + ∑ i, ht (z.val (y i)))

def w402889 : Prop := ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (y : Fin (M + 1) → F), y 0 = 1 →
  ∀ i, logHeight₁ (y i) ≤ logHeight y

def w472291 : Prop := ∀ (F B τ : Type) [Field F] [NumberField F] [Fintype B] (j : B → F) (u : B → τ → F)
  (a : InfinitePlace F → B) (b : FinitePlace F → B), w449595 j u a b ≤ ∑ β, logHeight₁ (j β)

def w639977 : Prop := ∀ (F B B' τ τ' η : Type) [Field F] [NumberField F] [Finite B] [Finite B'] [Finite τ]
  [Fintype η] (j : B → F) (u : B → τ → F) (j' : B' → F) (u' : B' → τ' → F) (y : η → F) (ψ : F) (N : ℕ),
  ψ ≠ 0 → (∀ β, j β ≠ 0) → (∀ β i, u β i ≠ 0) →
  (∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ k, w (y k) ≤ μ) → ∀ β, ∃ β', (∀ i', ∃ i, u' β' i' = u β i) ∧
    w (ψ * j β) ≤ N * μ * w (j' β') ∧ (IsNonarchimedean w → w (ψ * j β) ≤ μ * w (j' β'))) →
  ∀ a b, ∃ a' b', w449595 j u a b ≤ w449595 j' u' a' b' + finrank ℚ F * (N + ∑ k, ht (y k))

def w543407 : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ : Type) (v : τ → K),
  IntermediateField.adjoin ℚ (Set.range v) = ⊤ → ∀ G : Finset K, ∃ h : MvPolynomial τ ℤ, aeval v h ≠ 0 ∧
    ∀ (F : Type) [Field F] (v' : τ → F), (∀ f : MvPolynomial τ ℤ, aeval v f = 0 → aeval v' f = 0) → aeval v' h ≠ 0 →
      ∃ z : v294081 K F, (∀ g ∈ G, g ∈ z.A) ∧ ∀ i, z.val (v i) = v' i

def w164730 : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ τ' : Type) [Finite τ] (v : τ → K) (T : τ' → τ),
  (∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (v ∘ T))) (v i)) →
    ∃ h : MvPolynomial τ ℤ, aeval v h ≠ 0 ∧ ∀ (L : Type) [Field L] [CharZero L] (v' : τ → L),
      (∀ f : MvPolynomial τ ℤ, aeval v f = 0 → aeval v' f = 0) → aeval v' h ≠ 0 →
        ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (v' ∘ T))) (v' i)

def w276880 : Prop := ∀ (κ L : Type) [Field κ] [Field L] [Algebra κ L] (s : ℕ) (t y : Fin s → L),
  ¬ AlgebraicIndependent κ t → (∀ i, IsAlgebraic (IntermediateField.adjoin κ (Set.range t)) (y i)) →
    ¬ AlgebraicIndependent κ y

def w700617 : Prop := ∀ (K₀ : Type) [Field K₀] [CharZero K₀] (γ σ : Type) [Finite γ] [Finite σ] (e : σ → K₀),
  IntermediateField.adjoin ℚ (Set.range e) = ⊤ → ∀ I : Ideal (MvPolynomial (γ ⊕ σ) ℤ), I.IsPrime → w685947 I e →
    ∃ (X : v386368) (c : γ → X.K) (ι : K₀ →+* X.K) (T : Fin X.s → σ),
      X.κ = IntermediateField.adjoin ℚ (Set.range c) ∧ X.T = ι ∘ e ∘ T ∧
      IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ e))) = ⊤ ∧
      ∀ f, aeval (Sum.elim c (ι ∘ e)) f = 0 ↔ f ∈ I

def w228603 (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (𝒰 : v249888 P), ∀ ε > (0 : ℝ), ∀ (γ : Type) [Fintype γ]
  (X : v386368) (c : γ → X.K) (ι : P.K →+* X.K) (T₀ : Fin X.s → P.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → X.T = ι ∘ T₀ →
  IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen))) = ⊤ →
    ∃ (G₀ : Finset P.K) (G : Finset X.K) (e : ℕ), ∀ d ∈ 𝒟, ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (z₀ : v294081 P.K F) (z : v294081 X.K F),
        (∀ g ∈ G₀, g ∈ z₀.A) → (∀ g ∈ G, g ∈ z.A) → (∀ i, z.val (ι (𝒰.gen i)) = z₀.val (𝒰.gen i)) →
        (∀ j, ht (z.val (c j)) ≤ ρ * v563462 P z₀) → 𝒰.w899219 ε ρ z₀ →
          ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ η * v563462 P z₀) ∧
            eval (fun i => z.val (X.T i)) H = 0

def w329123 (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (𝒰 : v249888 P), ∀ ε > (0 : ℝ), ∀ s : ℕ,
  𝒰.w456945 𝒟 ε s → ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.v185394) ℤ))
    (h : MvPolynomial (γ ⊕ 𝒰.v185394) ℤ), I.IsPrime → w685947 I 𝒰.gen → h ∉ I → w387040 I h (s + 1) →
      ∃ h' ∉ I, 𝒰.w637907 𝒟 ε I h'

def w521228 (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (𝒰 : v249888 P), ∀ ε > (0 : ℝ), ∀ s : ℕ, 𝒰.w456945 𝒟 ε s

def w950249 : Prop := w866641 → w700617

def w598364 : Prop := w260402 → w402889 → w639977 → v910554 →
  ∀ 𝒟, v477383 𝒟 → w228603 𝒟

def w338617 : Prop := w543407 → w164730 → w276880 → w700617 →
  ∀ 𝒟, w228603 𝒟 → w329123 𝒟

def w204316 : Prop := ∀ 𝒟, w329123 𝒟 → w521228 𝒟

def w452511 : Prop := w260402 → w402889 → w472291 →
  ∀ 𝒟, w521228 𝒟 → w389554 𝒟 fun C L => C * (1 + L)

theorem w525313 (w129731 : w260402) (coordinate : w402889) (le : w472291)
    (compare : w639977) (point : w543407) (w363672 : w164730)
    (exchange : w276880) (w630204 : w950249) (relation : w598364)
    (part : w338617) (all : w204316) (final : w452511) : w631774 :=
  fun dual contraction 𝒟 gate => final w129731 coordinate le 𝒟 (all 𝒟
    (part point w363672 exchange (w630204 dual) 𝒟 (relation w129731 coordinate compare contraction 𝒟 gate)))

end w439130.V.v665907
