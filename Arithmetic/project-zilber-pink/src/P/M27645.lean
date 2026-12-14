module
public import P.M94440

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v477383
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492 w439130.One
open w439130.V.w214750.v126221 (subst)
open Fintype (card)

def w344055 : Prop := w450958 → ∀ (g e : ℕ) (τ Ψ K : Type) [Fintype Ψ] [Field K] (w : τ → K)
  (q : Ψ → K) (P Q : MvPolynomial (τ ⊕ Ψ) ℤ), (∀ f, w913216 e w (q f)) → v992012 g P → v992012 g Q →
  aeval (Sum.elim w q) Q ≠ 0 →
    w913216 (2 * (g + 1) * (card Ψ * e + 1)) w (aeval (Sum.elim w q) P / aeval (Sum.elim w q) Q)

def w805625 : Prop := w450958 → ∀ (g e : ℕ) (τ Ψ K S : Type) [Fintype Ψ] [Field K] [CommRing S]
  (y : τ → K) (w : τ → S) (num den : Ψ → MvPolynomial τ ℤ) (q : Ψ → K) (q' : Ψ → S),
  (∀ f, v992012 e (num f) ∧ v992012 e (den f)) → (∀ f, aeval y (den f) ≠ 0 ∧ aeval y (den f) * q f = aeval y (num f)) →
  (∀ f, IsUnit (aeval w (den f)) ∧ aeval w (den f) * q' f = aeval w (num f)) →
  w482214 (2 * (g + 1) * (card Ψ * e + 1)) y w → w482214 g (Sum.elim y q) (Sum.elim w q')

def w199437 : Prop := w450958 → ∀ (g : ℕ) (ι τ K : Type) [Fintype ι] [DecidableEq ι] [Field K] (w : τ → K)
  (M : Matrix ι ι (MvPolynomial τ ℤ)) (b : ι → MvPolynomial τ ℤ) (y : ι → K), (∀ i j, v992012 g (M i j)) →
  (∀ i, v992012 g (b i)) → (∀ u : ι → K, (∀ i, ∑ j, aeval w (M i j) * u j = 0) → u = 0) →
  (∀ i, ∑ j, aeval w (M i j) * y j = aeval w (b i)) → ∀ j, w913216 ((card ι + 1) * (g + card ι + 1)) w (y j)

def w319058 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : v963597 σ r)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ), 𝓛.v074912 g → 𝓛.w588642 x V A →
  ∀ l, (∀ i, w913216 (w023100 (card σ + r) g) (Sum.elim 𝓛.c x) (V i l)) ∧
    ∀ k, w913216 (w023100 (card σ + r) g) (Sum.elim 𝓛.c x) (A k l)

def w613565 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r r' D W l' : ℕ) (κ : w289150 σ s s' r)
  (S S' : Type) [CommRing S] [CommRing S'] (f : S →+* S') (z : w636955 (σ ⊕ Fin r) s s' r' S),
  (∀ i, κ.v408170 (z.map f) i = f (κ.v408170 z i)) ∧ κ.v929462 (z.map f) = f (κ.v929462 z) ∧
    (∀ i, κ.v493246 (z.map f) i = Prod.map f (Prod.map f id) (κ.v493246 z i)) ∧
    κ.w464261 (z.map f) D W l' = Prod.map f (Prod.map f id) (κ.w464261 z D W l')

def w555524 : Prop := w450958 → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r r' D W l' : ℕ)
  (κ : w289150 σ s s' r), s' ≤ card σ → κ.w225876 W →
  let z := w107888 (σ ⊕ Fin r) s s' r'
  let b := w988167 (card σ + r) W D l'
  (∀ i, v992012 b (κ.v408170 z i)) ∧ v992012 b (κ.v929462 z) ∧
    (∀ i, v992012 b (κ.v493246 z i).1 ∧ v992012 b (κ.v493246 z i).2.1) ∧
    v992012 b (κ.w464261 z D W l').1 ∧ v992012 b (κ.w464261 z D W l').2.1

def w103119 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ),
  {κ : w289150 σ s s' r | κ.w225876 W}.Finite ∧
    Set.ncard {κ : w289150 σ s s' r | κ.w225876 W} ≤ w410924 (card σ + r) s' W

def w788669 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s' r' : ℕ) (A : Matrix (Fin s') σ ℚ)
  (ν : Matrix (Fin r') σ ℚ), (∀ z : σ → ℚ, ∃ y y', z = Matrix.vecMul y A + Matrix.vecMul y' ν) →
  ∃ span : σ → Fin s' ⊕ Fin r', (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) (span j)).det ≠ 0

def w442852 : Prop := w450958 → w199437 → w319058

end w439130.v262029.w988133.v477383
