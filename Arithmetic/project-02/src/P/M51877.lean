import P.M29161
import P.M25736

noncomputable section

namespace w439130.w893729.v240138

open Module w902588 w848704 w285463 Scheme IsLocalRing

set_option linter.unusedVariables false

def v475981 {B E : Type} [CommRing B] [Field E] (c : Set B) (δ : B → B) (Q : ValuationSubring E) : Prop :=
  ∀ (P : B →+* Q) (R : E) (ρ : B → Q), (∃ b, P (δ b) ≠ 0) → (∀ b, (ρ b : E) = R * P (δ b)) →
    (∀ (M : Type) [AddCommGroup M] [Module Q M] (D : B →+ M), (∀ a b, D (a * b) = P a • D b + P b • D a) →
      (∀ a ∈ c, D a = 0) → ∀ b b', ρ b • D b' = ρ b' • D b) → R ∈ Q

def w507421 : Prop := ∀ (A B E : Type) [CommRing A] [CommRing B] [Field E] [Algebra A B] (δ : Derivation A B B)
  (Q : ValuationSubring E), w251316 δ → w300133 δ → v475981 (.range (algebraMap A B)) δ Q

section

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (d : Derivation F K K)

def w472901 (A B : Set K) : Prop := ∀ W : ValuationSubring K, A ⊆ W → B ⊆ W → ∀ a ∈ A, ∃ s ∈ B, s ∉ W.nonunits ∧ s * a ∈ B

variable {n : ℕ} (B : Fin n → Subalgebra O K) (θ : Fin n → K) (δ : ∀ i, B i → B i)

structure v776336 : Prop where
  patch : ∀ i, w039318 O d (B i) (θ i)
  cover : ∀ W : ValuationSubring K, Scheme.w652623 O W → ∃ i, (B i : Set K) ⊆ W
  w107538 : ∀ i b, (δ i b : K) = d b / θ i
  bound : ∀ i (Q : ValuationSubring w687479), v475981 (.range (algebraMap O (B i))) (δ i) Q
  gen : ∀ i (W : ValuationSubring K), w285463.Over F W → (B i : Set K) ⊆ W → ∃ b ∈ B i, d b / θ i ∉ W.nonunits
  w537560 : ∀ i j, w472901 (B i : Set K) (B j) ∧
    ∀ W : ValuationSubring K, (B i : Set K) ⊆ W → (B j : Set K) ⊆ W → θ i / θ j ∈ W
  w649625 : ∀ W : ValuationSubring K, Scheme.w652623 O W → ∃ (w : ℕ) (s : K) (A : Subring K),
    (∀ i, s / θ i ^ w ∈ B i ∧ w472901 (B i) (A : Set K)) ∧
    (A : Set K) ⊆ W ∧ ∀ (V : ValuationSubring K) i, (B i : Set K) ⊆ V → ((A : Set K) ⊆ V ↔ s / θ i ^ w ∉ V.nonunits)

end

def w945402 (p : ∀ {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F w687479] [Algebra K₀ K]
    [Algebra w687479 K] (_ : Frame w687479 K) (_ : Derivation F K₀ K₀) (O : ValuationSubring F) (Q : ValuationSubring w687479),
    (O →+* Q) → Prop) : Prop := w771678 fun {F _ _} _ _ _ _ _ _ _ _ X d => ∀ (O : ValuationSubring F)
  (Q : ValuationSubring w687479) (ι : O →+* Q), O ≠ ⊤ → (∀ a, algebraMap F w687479 a ∈ Q ↔ a ∈ O) →
    (∀ a, (ι a : w687479) = algebraMap F w687479 a) → p X d O Q ι

def w470615 : Prop := w945402 fun {_ K₀ K} _ _ _ _ _ _ _ _ d O Q ι => ∀ B θ, w039318 O d B θ →
  ∀ e : B →+* ResidueField Q, (∀ a, e (algebraMap O B a) = residue Q (ι a)) → ∃ (P : w877358 w687479 K) (π : B →+* Q),
    ∀ b : B, P.v494659 0 (algebraMap K₀ K b) ∧ P.val (algebraMap K₀ K b) = π b ∧ residue Q (π b) = e b

def ring {K₀ : Type} (K : Type) [Field K₀] [Field K] [Algebra K₀ K] [Algebra w687479 K] (B : Set K₀)
    (Q : ValuationSubring w687479) : Subring K := .closure (algebraMap K₀ K '' B ∪ algebraMap w687479 K '' Q)

def w816080 : Prop := w945402 fun {_ K₀ K} _ _ _ _ _ _ _ _ d O Q ι => ∀ B θ, w039318 O d B θ →
  ((∃ W : ValuationSubring K₀, Scheme.w652623 O W ∧ (B : Set K₀) ⊆ W) → ∀ h : K, h ≠ 0 →
    (∀ P : w877358 w687479 K, (∀ b ∈ B, P.v494659 0 (algebraMap K₀ K b)) → P.v494659 0 h) → ∃ (κ : w687479)
      (_ : κ • h ∈ ring K (B : Set K₀) Q), (∃ e : ring K (B : Set K₀) Q →+* ResidueField Q,
        (∀ (a : Q) ha, e ⟨algebraMap w687479 K a, ha⟩ = residue Q a) ∧ e ⟨κ • h, ‹_›⟩ ≠ 0) ∧
      ∃ W : ValuationSubring K, (∀ a, algebraMap w687479 K a ∈ W ↔ a ∈ Q) ∧ (∀ b ∈ B, algebraMap K₀ K b ∈ W) ∧
        κ • h ∉ W.nonunits ∧ ∃ b ∈ B, ∀ a ∈ Q, algebraMap K₀ K b - algebraMap w687479 K a ∉ W.nonunits) ∧
  ∀ (M : Type) [AddCommGroup M] [Module Q M] (D : B →+ M), (∀ (a : O) b, D (a • b) = ι a • D b) →
    ∀ (r : ℕ) (a : Fin r → Q) (b : Fin r → B), ∑ l, (a l : w687479) • algebraMap K₀ K (b l) = 0 → ∑ l, a l • D (b l) = 0

def Core : Prop := w945402 fun {_ K₀ K} _ _ _ _ _ _ _ X d O Q ι => ∀ (n : ℕ) (B : Fin n → Subalgebra O K₀) θ δ,
  v776336 O d B θ δ →
  ∀ (N : ℕ) (G : Fin N → K₀) (g : ∀ i, Fin N → B i), v359387 O d B θ 2 G → (∀ i j, (g i j : K₀) = G j / θ i ^ 2) →
  ∀ (r : ℕ) (i : Fin r → Fin n) (e : ∀ l, B (i l) →+* ResidueField Q),
    (∀ l, (∀ a, e l (algebraMap O _ a) = residue Q (ι a)) ∧ ∀ b, e l (δ _ b) = 0) →
    (∀ l l', (∀ b : B (i l), ∃ s a : B (i l'), e l' s ≠ 0 ∧ (s : K₀) * b = a ∧ e l' s * e l b = e l' a) → l = l') →
      LinearIndependent (ResidueField Q) fun l j => e l (g (i l) j)

def w265860 : Prop := w507421
def w970138 : Prop := w123865 → w325526 → w470615
def w245073 : Prop := w123865 → w325526 → w816080
def w228006 : Prop := w123865 → w325526 → w470615 → w816080 → Core

end w439130.w893729.v240138
