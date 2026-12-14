module
public import P.M90271

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v477383
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492 w439130.One w439130.V.v621234
open w439130.V.w214750.v126221 (subst)
open w439130.w966260.Core (v827334)
open Fintype (card)

def w888162 (N s' W : ℕ) : ℕ := 8 * (N + 1) ^ 2 * (w410924 N s' W + 1)

def w085921 (N g W D l' : ℕ) : ℕ :=
  100 * (w988167 N W D l' + w023100 N g + 3) * (N + 1) ^ 2 * (w023100 N g + g + 2)

def w557289 (a g : ℕ) : ℕ := (a + g + 2) ^ (5 * a + 50)

def w193424 {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : v963597 σ r) (ε : Fin s ≃ σ) (W D l' : ℕ)
    (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (span : σ → Fin 𝓛.s ⊕ Fin r') : Set ℚ :=
  let z := w426520 ε x V A ν
  {y | y ≠ 0 ∧ ((∃ k, y = w238639 z k) ∨ y = aeval x (v882934 fun i => subst 𝓛.c (𝓛.ρ i)) ∨
    y = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else w021680 𝓛.c (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det ∨
    y = (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det ∨
    ∃ κ : w289150 σ s 𝓛.s r, κ.v703907 z W ∧ (y = κ.v929462 z ∨ (∃ i, y = κ.v408170 z i) ∨
      y = (κ.w464261 z D W l').1 / (κ.w464261 z D W l').2.1 ∨ ∃ i, y = (κ.v493246 z i).1 / (κ.v493246 z i).2.1))}

def w605736 {σ : Type} {r : ℕ} (𝓛 : v963597 σ r) (γ' : Type) :
    σ ⊕ Fin r → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ
  | .inl l => rename (Sum.map Sum.inl Sum.inl) (𝓛.R l)
  | .inr i => rename (Sum.map Sum.inl id) (𝓛.ρ i)

def w459132 : Prop := w450958 → ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ'] (s r r' g D W l' : ℕ)
  (𝓛 : v963597 σ r) (ε : Fin s ≃ σ) (c' : γ' → ℚ) (x : σ ⊕ Fin r → ℚ) V A (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
  (span : σ → Fin 𝓛.s ⊕ Fin r'), 𝓛.v074912 g → 𝓛.w588642 x V A → r' ≤ card σ →
  (∀ b l, w913216 g (Sum.elim c' x) (ν b l)) →
  let P := w193424 𝓛 ε W D l' x V A ν span
  P.Finite ∧ P.ncard ≤ w888162 (card σ + r) 𝓛.s W ∧
    ∀ y ∈ P, w913216 (w085921 (card σ + r) g W D l') (Sum.elim (Sum.elim 𝓛.c c') x) y

def w524929 : Prop := ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : v963597 σ r) (c' : γ' → ℚ)
  (x : σ ⊕ Fin r → ℚ) V A, 𝓛.v074912 g → 𝓛.w588642 x V A → (∀ i, v992012 g (w605736 𝓛 γ' i)) ∧
    w991101 (Finset.univ.map (𝓛.e.trans (Function.Embedding.inl)))
      (fun i => subst (Sum.elim 𝓛.c c') (w605736 𝓛 γ' i)) x

def w995937 : Prop := ∀ (σ γ' γ Φ ψ Ψ : Type) [Fintype σ] [DecidableEq σ] [Fintype Ψ]
  (s r r' δ g e W D l' : ℕ) (𝓛 : v963597 σ r) (𝒩 : w851305 σ s 𝓛.s r r' Φ ψ) (𝓜 : v827334 γ 𝓛.s Φ Unit)
  (I : Ideal (MvPolynomial γ ℤ)) (c' : γ' → ℚ) (w874362 : 𝓛.γ ⊕ γ' → γ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (num den : Ψ → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)
  (co : σ ⊕ Fin r → Φ) (sym : Ψ → Φ), w072041 𝓜 I → q ∘ co = x →
  w195455 𝓛 𝒩 δ g W D l' x V A ν q (Sum.elim co sym) →
  (∀ f, v992012 e (num f) ∧ v992012 e (den f) ∧ w021680 (Sum.elim 𝓛.c c') x (den f) ≠ 0 ∧
    w021680 (Sum.elim 𝓛.c c') x (den f) * q (sym f) = w021680 (Sum.elim 𝓛.c c') x (num f)) →
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin 𝓛.s → S) (Θ : S) (v : Φ → S), w094771 I c → w884527 𝓜 c T Θ v →
    (∀ i, v (co (.inl (𝓛.e i))) = T i) →
    (∀ f, IsUnit (w021680 (c ∘ w874362) (v ∘ co) (den f)) ∧
      v (sym f) * w021680 (c ∘ w874362) (v ∘ co) (den f) = w021680 (c ∘ w874362) (v ∘ co) (num f)) →
    (∀ h, v992012 (2 * (w326601 (card σ + r) g W D l' + 1) * (card Ψ * e + 1)) h →
      w021680 (Sum.elim 𝓛.c c') x h = 0 → w021680 (c ∘ w874362) (v ∘ co) h = 0) →
    𝒩.w323743 𝓛 δ D W l' (c ∘ w874362 ∘ Sum.inl) T v

def w360396 : Prop := ∀ a g N s' W D l' : ℕ, N ≤ a → s' ≤ a → W ≤ a ^ 3 → D ≤ W → l' ≤ D →
  2 * g + w888162 N s' W ≤ w557289 a g ∧ w085921 N g W D l' ≤ w557289 a g ∧
    2 * (w326601 N g W D l' + 1) * (w888162 N s' W * w085921 N g W D l' + 1) ≤ w557289 a g ∧
    w410924 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ w557289 a g ∧ 4 * (W + 1) * (D + l' + N + 2) ≤ w557289 a g ∧
    w557289 a g ≤ w522146 a g

def w616800 : Prop := w319058 → w344055 → w613565 → w555524 → w103119 →
  w459132
def w940377 : Prop := w450958 → w805625 → w592935 → w864699 → w025383 → w613565 →
  w995937
def w973543 : Prop := w524929 → w459132 → w788669 → w103119 → w995937 → w360396 →
  w055664

end w439130.v262029.w988133.v477383
