module
public import P.M55377
public import P.M66704

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.w838338
open w351061 NumberField MvPolynomial w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v126221
open Fintype (card)

open Classical in
def w190533 (X : w289150) {τ : Type} (S : v750023 (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ) :
    S.γ ⊕ τ → MvPolynomial ((Fin X.m ⊕ Fin X.s) ⊕ (S.γ ⊕ τ)) ℤ :=
  Sum.elim
    (fun j => if h : ∃ k, a k = j then MvPolynomial.X (.inr (.inl j)) - MvPolynomial.X (.inl (.inl h.choose))
      else if j ∈ S.U then 0 else rename (fun l => Sum.inr (Sum.inl l)) (S.H j))
    (fun t => if (Sum.inr t : Fin X.s ⊕ τ) ∈ S.T then 0 else
      rename (Sum.elim (fun l => Sum.inr (Sum.inl l)) (Sum.elim (fun i => Sum.inl (Sum.inr i)) fun t' => Sum.inr (Sum.inr t')))
        (S.R (.inr t)))

open Classical in
def w799342 (X : w289150) {τ : Type} [Fintype τ] (S : v750023 (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ) : Finset (S.γ ⊕ τ) :=
  (S.U.filter fun j => ∀ k, a k ≠ j).disjSum (Finset.univ.filter fun t => (Sum.inr t : Fin X.s ⊕ τ) ∈ S.T)

def w297822 (X : w289150) {τ : Type} (S : v750023 (Fin X.s ⊕ τ)) {K' : Type} [Field K'] [Algebra X.K K']
    (x' : S.γ ⊕ τ → K') : X.γ ⊕ S.γ → K' :=
  Sum.elim (algebraMap X.K K' ∘ X.c) fun j => x' (.inl j)

def w729816 {σ τ : Type} (S : v750023 σ) {K' : Type} (x' : S.γ ⊕ τ → K') : S.U → K' := fun j => x' (.inl j)

def w282623 (X : w289150) {τ : Type} (S : v750023 (Fin X.s ⊕ τ)) {K' : Type} [Field K'] [Algebra X.K K']
    (x' : S.γ ⊕ τ → K') : S.T → K' := fun i => Sum.elim (algebraMap X.K K' ∘ X.T) (x' ∘ .inr) i

def w263211 (X : w289150) {τ : Type} (S : v750023 (Fin X.s ⊕ τ)) {K' : Type} [Field K'] [Algebra X.K K']
    (x' : S.γ ⊕ τ → K') : S.U ⊕ S.T → K' :=
  Sum.elim (w729816 S x') (w282623 X S x')

def w325260 : Prop := ∀ (X : w289150) (τ : Type) [Fintype τ] (ω : τ → ℚ) (S : v750023 (Fin X.s ⊕ τ)) (c : S.γ → ℚ)
  (a : Fin X.m ↪ S.γ), S.w588642 c (Sum.elim (X.z.val ∘ X.T) ω) → (∀ i, Sum.inl i ∈ S.T) →
  (∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))) →
    w991101 (w799342 X S a) (fun i => subst (X.z.val ∘ X.y) (w190533 X S a i)) (Sum.elim c ω)

def w836347 : Prop := ∀ (X : w289150) (g : ℕ), X.v074912 g → Subfield.closure (X.z.A : Set X.K) = ⊤

def w797885 : Prop := Field.w955944 → ∀ (G : ℕ → ℕ), v074912.v961944 G → ∀ (X : w289150) (g : ℕ) (τ : Type)
  [Fintype τ] (ω : τ → ℚ) (S : v750023 (Fin X.s ⊕ τ)) (c : S.γ → ℚ) (a : Fin X.m ↪ S.γ) (K' : Type) [Field K']
  [CharZero K'] [Algebra X.K K'] (x' : S.γ ⊕ τ → K') (z' : v294081 K' ℚ), X.s + card τ ≤ 2 * g → S.v074912 g →
  S.w588642 c (Sum.elim (X.z.val ∘ X.T) ω) → (∀ i, Sum.inl i ∈ S.T) →
  (∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))) →
  (∀ f ∈ X.z.A, algebraMap X.K K' f ∈ z'.A ∧ z'.val (algebraMap X.K K' f) = X.z.val f) →
  (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = Sum.elim c ω i) →
  (∀ i ∉ w799342 X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (w190533 X S a i) = 0) →
    (∀ j, w854558 (G (3 * g)) (w729816 S x') (x' (.inl j))) ∧ ∀ l, w854558 (G (3 * g)) (w263211 X S x') (x' l)

def w105980 : Prop := ∀ (X : w289150) (g : ℕ) (τ : Type) [Fintype τ] (S : v750023 (Fin X.s ⊕ τ))
  (a : Fin X.m ↪ S.γ) (K' : Type) [Field K'] [CharZero K'] [Algebra X.K K'] (x' : S.γ ⊕ τ → K'), X.v074912 g →
  (∀ i, Sum.inl i ∈ S.T) → (∀ k, a k ∈ S.U) →
  (∀ i ∉ w799342 X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (w190533 X S a i) = 0) →
  AlgebraicIndependent X.K (fun t : w799342 X S a => x' t) → AlgebraicIndependent ℚ (w263211 X S x')

def w757657 : Prop := ∀ (X : w289150) (g : ℕ), X.v074912 g → ∀ k, IsAlgebraic (gen (X.c ∘ X.j)) (X.c k)

def w642516 : Prop := ∀ (K K' ι : Type) [Field K] [Field K'] [CharZero K'] [Algebra K K'] (x : ι → K'),
  IntermediateField.adjoin K (Set.range x) = ⊤ → ∀ u : Derivation ℚ K' K', (∀ f, u (algebraMap K K' f) = 0) →
    (∀ i, u (x i) = 0) → u = 0

def w499161 : Prop := ∀ (g g' : ℕ) (τ τ' K K' : Type) [CommRing K] [CommRing K'] (φ : K →+* K') (e : τ → τ')
  (y : τ → K) (y' : τ' → K') (x : K), Function.Injective e → (∀ t, y' (e t) = φ (y t)) → g ≤ g' →
    w854558 g y x → w854558 g' y' (φ x)

def w653097 : Prop := Field.v386368.w377997 → w105980 → w757657 →
  w499161 → ∀ (X : w289150) (g e : ℕ) (τ : Type) [Fintype τ] (S : v750023 (Fin X.s ⊕ τ)) (a : Fin X.m ↪ S.γ)
  (K' : Type) [Field K'] [CharZero K'] [Algebra X.K K'] (x' : S.γ ⊕ τ → K'), X.v074912 g → (∀ i, Sum.inl i ∈ S.T) →
  (∀ k, a k ∈ S.U) →
  (∀ i ∉ w799342 X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (w190533 X S a i) = 0) →
  AlgebraicIndependent X.K (fun t : w799342 X S a => x' t) → IntermediateField.adjoin X.K (Set.range x') = ⊤ →
  (∀ j, w854558 e (w729816 S x') (x' (.inl j))) → (∀ l, w854558 e (w263211 X S x') (x' l)) →
    IsTranscendenceBasis (gen (w297822 X S x')) (w282623 X S x')

def w016207 : Prop := w866641 → w105980 → w642516 → w499161 → ∀ (X : w289150)
  (g e : ℕ) (τ : Type) [Fintype τ] (ω : τ → ℚ) (S : v750023 (Fin X.s ⊕ τ)) (c : S.γ → ℚ) (a : Fin X.m ↪ S.γ)
  (K' : Type) [Field K'] [CharZero K'] [Algebra X.K K'] (x' : S.γ ⊕ τ → K') (z' : v294081 K' ℚ), X.v074912 g →
  card τ ≤ g → S.v074912 g → 8 * g ≤ e → (∀ i, Sum.inl i ∈ S.T) → (∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))) →
  v547350 z' → (∀ f ∈ X.z.A, algebraMap X.K K' f ∈ z'.A ∧ z'.val (algebraMap X.K K' f) = X.z.val f) →
  (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = Sum.elim c ω i) →
  (∀ i ∉ w799342 X S a, aeval (Sum.elim (algebraMap X.K K' ∘ X.y) x') (w190533 X S a i) = 0) →
  AlgebraicIndependent X.K (fun t : w799342 X S a => x' t) → IntermediateField.adjoin X.K (Set.range x') = ⊤ →
  (∀ l, w854558 e (w263211 X S x') (x' l)) → IsTranscendenceBasis (gen (w297822 X S x')) (w282623 X S x') →
    ∃ (X' : w289150) (ε : w289150.v938478 X X'), ε.w127107 ω ∧ X'.v074912 e ∧
      (∀ k', (∃ k, X'.z.val (X'.c k') = X.z.val (X.c k)) ∨ ∃ k, X'.z.val (X'.c k') = c k) ∧
      (∀ (h : ℕ) (J : ℝ), X.w639170 h J → (∀ t, ht (ω t) ≤ h * J) → X'.w639170 h J) ∧
      ∀ e' r, X'.w069332 e' r → w536890 e' (S.v456095 c (Sum.elim (X.z.val ∘ X.T) ω)) ∨
        w739731 e' r fun i : S.T => Sum.elim (X.z.val ∘ X.T) ω i

end w439130.v262029.w374723.w838338
