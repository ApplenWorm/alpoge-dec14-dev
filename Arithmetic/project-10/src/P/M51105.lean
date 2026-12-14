module
public import Mathlib

@[expose] public section

namespace w439130.V.w618655
open MvPolynomial

def w767388 (G : ℕ → ℕ) : Prop := Monotone G ∧ ∀ b, (b + 2) ^ (b + 2) ≤ G b

def w126701 (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b

def Lift (G G' : ℕ → ℕ) : Prop := w767388 G ∧ ∀ b, G^[99] b ≤ G' b

def v383889 (i : ℕ) (G G' : ℕ → ℕ) : Prop := w767388 G ∧ ∀ b, w126701^[i] G b ≤ G' b

def w855058 (G : ℕ → ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ G' : ℕ → ℕ, (∀ b, G b ≤ G' b) → P G'

def v992012 (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

def w596923 (g : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ g ∧ ∀ k, v992012 g (q.coeff k)

def w536890 (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ v992012 e H ∧ aeval t H = 0

def w854558 (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  w536890 g fun o : Option τ => o.elim x y

def w913216 (g : ℕ) {τ K : Type} [CommRing K] (w : τ → K) (x : K) : Prop :=
  ∃ a b : MvPolynomial τ ℤ, v992012 g a ∧ v992012 g b ∧ aeval w b ≠ 0 ∧ aeval w b * x = aeval w a

def w991101 {ι R F : Type} [Fintype ι] [CommRing R] [Field F] [Algebra R F] (T : Finset ι) (ρ : ι → MvPolynomial ι R)
    (x : ι → F) : Prop :=
  (∀ i ∉ T, aeval x (ρ i) = 0) ∧ ∀ v : ι → F, (∀ l ∈ T, v l = 0) →
    (∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0) → v = 0

def w440010 {τ K F : Type} [CommRing K] [CommRing F] (w : τ → K) (w' : τ → F) : Prop :=
  ∀ f : MvPolynomial τ ℤ, aeval w f = 0 → aeval w' f = 0

def w648276 : Prop := ∀ G, w767388 G → (∀ b, b < G b) ∧ (∀ i, w767388 G^[i + 1]) ∧ w767388 (w126701 G) ∧
  (∀ i j b b', i ≤ j → b ≤ b' → G^[i] b ≤ G^[j] b') ∧
  (∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b ∧
    2 ^ x ≤ G^[i + 1] b ∧ x.factorial ≤ G^[i + 1] b ∧ G x ≤ G^[i + 1] b) ∧ (∀ b, 10 ^ 9 ≤ G^[3] b) ∧
  (∀ (b n : ℕ) (x : ℕ → ℕ), n ≤ G^[97] b → x 0 ≤ G^[99] b → (∀ j < n, x (j + 1) ≤ G^[99] (x j)) →
    G^[99] (x n) ≤ w126701 G b) ∧
  (∀ i j, i < j → Lift G^[99 ^ i] G^[99 ^ j]) ∧ (∀ i ≤ 99, ∀ b, G^[99 ^ i] b ≤ w126701 G b) ∧
  (∀ i j, v383889 i G (w126701^[i + j] G)) ∧ ∀ i G', v383889 (i + 1) G G' → Lift G G' ∧ v383889 i (w126701 G) G'

def w011933 : Prop := ∀ G : ℕ → ℕ, Computable G → Computable (w126701 G)

def w450958 : Prop := ∀ (σ τ : Type) (g g' : ℕ) (P Q : MvPolynomial σ ℤ),
  (g ≤ g' → v992012 g P → v992012 g' P) ∧ v992012 g (0 : MvPolynomial σ ℤ) ∧ (∀ i : σ, v992012 1 (X i : MvPolynomial σ ℤ)) ∧
  (∀ m : ℤ, m.natAbs ≤ 2 ^ g → v992012 g (C m : MvPolynomial σ ℤ)) ∧ (v992012 g P → v992012 g (-P)) ∧
  (v992012 g P → v992012 g Q → v992012 (g + 1) (P + Q)) ∧ (v992012 g P → v992012 g' Q → v992012 (g + g') (P * Q)) ∧
  (v992012 g P → ∀ k, v992012 (k * g) (P ^ k)) ∧ (v992012 g P → ∀ i, v992012 (2 * g) (pderiv i P)) ∧
  (v992012 g P → ∀ f : σ → τ, v992012 g (rename f P)) ∧ (v992012 g P → P.support.card ≤ 2 ^ g) ∧
  (v992012 g P → ∀ f : σ → MvPolynomial τ ℤ, (∀ i, v992012 g' (f i)) → v992012 (g + g * g') (aeval f P)) ∧
  (∀ (s : Finset τ) (f : τ → MvPolynomial σ ℤ), (∀ i ∈ s, v992012 g (f i)) →
    v992012 (g + s.card) (∑ i ∈ s, f i) ∧ v992012 (s.card * g) (∏ i ∈ s, f i)) ∧
  (∀ [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ)), (∀ i j, v992012 g (M i j)) →
    v992012 (Fintype.card τ * (g + Fintype.card τ)) M.det) ∧
  (∀ R : MvPolynomial (σ ⊕ τ) ℤ, v992012 g R → ∀ a, v992012 g ((sumAlgEquiv ℤ σ τ R).coeff a)) ∧
  (∀ R : MvPolynomial (Option σ) ℤ, v992012 g R → w596923 g (optionEquivLeft ℤ σ R)) ∧
  ∀ R : MvPolynomial (Option σ) ℤ, w596923 g (optionEquivLeft ℤ σ R) → v992012 (2 * g + 1) R

end w439130.V.w618655
