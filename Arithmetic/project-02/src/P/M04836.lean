module
public import P.M66245

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.Field.v155653
open w351061 NumberField Height MvPolynomial Module
open w439130.V w439130.V.w618655 w439130.V.w618655.Field
open Fintype (card)

def w475467 : Prop := ∀ (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v v' : σ → σ ⊕ ν → F), v732650 ρ x v → v732650 ρ x v' → v = v'

def w755619 : Prop := ∀ (σ ν K F : Type) [Fintype σ] [Fintype ν] [DecidableEq ν] [Field K] [Field F]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x' : σ ⊕ ν → K) (x : σ ⊕ ν → F), w440010 x' x →
  (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
    (Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ i))).det ≠ 0

def w001057 : Prop := ∀ G : ℕ → ℕ, w767388 G → v074912.v602443 G → ∀ (g : ℕ) (σ ν F : Type) [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F] (S : v750023 σ) (X : v386368) (c' : S.γ → X.K)
  (x' : σ ⊕ ν → X.K) (c : S.γ → F) (x : σ ⊕ ν → F), v686540 (G g) X (S.v456095 c' (x' ∘ .inl)) c' x' →
  w440010 (Sum.elim c' x') (Sum.elim c x) → ¬ AlgebraicIndependent ℚ (x' ∘ .inl) → w536890 (G^[10] g) (x ∘ .inl)

def w249744 : Prop := ∀ G : ℕ → ℕ, w767388 G → v074912.v602443 G → w659887 G → ∀ (g : ℕ) (σ ν : Type) [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (S : v750023 σ) (X : v386368) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K)
  (𝒢 : Finset X.K), v686540 (G g) X (S.v456095 c' (x' ∘ .inl)) c' x' → w133511 (G^[30] g) (S.v456095 c' (x' ∘ .inl)) 𝒢 →
  ∀ (F : Type) [Field F] (c : S.γ → F) (x : σ ⊕ ν → F), w440010 (Sum.elim c' x') (Sum.elim c x) →
    w536890 (G^[60] g) (S.v456095 c (x ∘ .inl)) ∨ ∃ z : v294081 X.K F, (∀ f ∈ 𝒢, f ∈ z.A) ∧
      (∀ j, c' j ∈ z.A ∧ z.val (c' j) = c j) ∧ ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l

def w903927 : Prop := ∀ G : ℕ → ℕ, w767388 G → v074912.v602443 G → w747220 G → ∀ (g : ℕ) (σ ν : Type)
  [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : v750023 σ)
  (X : v386368) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K), card (σ ⊕ ν) ≤ g → (∀ i, v992012 g (ρ i)) →
  v686540 (G g) X (S.v456095 c' (x' ∘ .inl)) c' x' → (∀ i, aeval x' (ρ i) = 0) →
  (Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ i))).det ≠ 0 →
    ∃ v' : σ → σ ⊕ ν → X.K, v732650 ρ x' v' ∧ (∀ s l, w854558 (G^[5] g) (S.v456095 c' (x' ∘ .inl)) (v' s l)) ∧
      ∀ I, w854558 (G^[5] g) (S.v456095 c' (x' ∘ .inl)) (w015344 x' v' I)

def w566937 : Prop := w475467 → ∀ (σ ν K F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Field K] [Field F] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (z : v294081 K F) (x' : σ ⊕ ν → K)
  (v' : σ → σ ⊕ ν → K) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), v732650 ρ x' v' → v732650 ρ x v →
  (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) → (∀ s l, v' s l ∈ z.A) → ∀ s l, z.val (v' s l) = v s l

def w129259 : Prop := w475467 → w116457 → ∀ (σ ν K : Type) [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Field K] [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x' : σ ⊕ ν → K) (v' : σ → σ ⊕ ν → K),
  v732650 ρ x' v' → AlgebraicIndependent ℚ (x' ∘ .inl) →
    ∃ (K₀ : Type) (_ : Field K₀) (_ : CharZero K₀) (ι : K₀ →+* K)
      (w107538 : Basis (Fin (card σ)) K₀ (Derivation ℚ K₀ K₀)) (x₀ : σ ⊕ ν → K₀) (e : Fin (card σ) ≃ σ),
      (⊤ : IntermediateField ℚ K₀).FG ∧ ι ∘ x₀ = x' ∧
      ∀ I : σ → σ ⊕ ν, ι (w693344 w107538 (x₀ ∘ I ∘ e)) = w015344 x' v' I

def w854014 : Prop := ∀ G : ℕ → ℕ, w767388 G → v074912.v602443 G → w395321 G →
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (S : v750023 σ) (X : v386368)
    (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (v' : σ → σ ⊕ ν → X.K) (w065508 : Fin X.s ≃ S.T)
    (K₀ : Type) [Field K₀] [CharZero K₀] (ι : K₀ →+* X.K) (w107538 : Basis (Fin (card σ)) K₀ (Derivation ℚ K₀ K₀))
    (x₀ : σ ⊕ ν → K₀) (e : Fin (card σ) ≃ σ),
    card (σ ⊕ ν) ≤ g → (∀ i, X.T i = x' (.inl (w065508 i))) → v686540 (G g) X (S.v456095 c' (x' ∘ .inl)) c' x' →
    (∀ s l, w854558 (G^[5] g) (S.v456095 c' (x' ∘ .inl)) (v' s l)) →
    (∀ I, w854558 (G^[5] g) (S.v456095 c' (x' ∘ .inl)) (w015344 x' v' I)) →
    (⊤ : IntermediateField ℚ K₀).FG → ι ∘ x₀ = x' →
    (∀ I : σ → σ ⊕ ν, ι (w693344 w107538 (x₀ ∘ I ∘ e)) = w015344 x' v' I) →
    ∃ 𝒢 : Finset X.K, w133511 (G^[30] g) (S.v456095 c' (x' ∘ .inl)) 𝒢 ∧ (∀ s l, v' s l ∈ 𝒢) ∧
      ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
        ∀ (z : v294081 X.K F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), (∀ f ∈ 𝒢, f ∈ z.A) →
          (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) → (∀ j, c' j ∈ z.A ∧ z.val (c' j) = c j) →
          (∀ s l, z.val (v' s l) = v s l) → w899219 g x v →
          G^[60] g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
          (∀ j, G^[60] g' * ht (c j) ≤ ∑ l, ht (x l)) →
          w739731 (G^[60] g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def w665151 : Prop := w475467 → w755619 → w001057 → w249744 → w903927 → w566937 →
  w129259 → w854014 → w247632

end w439130.v262029.w374723.Field.v155653
