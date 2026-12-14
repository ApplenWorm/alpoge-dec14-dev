import P.M24606
import P.M27190

noncomputable section
namespace w439130.v274497.v827334
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492 w439130.One w439130.V.v621234
open w439130.V.w214750.v126221 (subst)
open w439130.w966260.Core (v827334)
open Fintype (card)
open w439130.v262029.w988133.v477383

def w319058 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : v963597 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F}
  (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), 𝓛.v074912 g → w588642 𝓛 c₀ x V A →
  ∀ l, (∀ i, w913216 (w023100 (card σ + r) g) (Sum.elim c₀ x) (V i l)) ∧
    ∀ k, w913216 (w023100 (card σ + r) g) (Sum.elim c₀ x) (A k l)

def w788669 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s' r' : ℕ) {F : Type} [Field F]
  (A : Matrix (Fin s') σ F)
  (ν : Matrix (Fin r') σ F), (∀ z : σ → F, ∃ y y', z = Matrix.vecMul y A + Matrix.vecMul y' ν) →
  ∃ span : σ → Fin s' ⊕ Fin r', (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) (span j)).det ≠ 0

def w442852 : Prop := w450958 → w199437 → w319058

structure w195455 {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : v963597 σ r)
  {F : Type} [Field F] (c₀ : 𝓛.γ → F)
    (𝒩 : w851305 σ s 𝓛.s r r' Φ ψ) (δ g W D l' : ℕ) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) : Prop where
  size : 𝓛.v074912 g
  degree : ∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ
  point : w588642 𝓛 c₀ x V A
  normal : ∀ b, w718181 𝓛 c₀ x (ν b)
  names : 𝒩.name.map (fun o => o.elim 0 q) = w426520 𝒩.ε x V A ν
  named : ∀ k φ, w238639 𝒩.name k = some φ → φ ∈ Set.range nm
  jacobian : ∃ p, q (nm p) = aeval x (v882934 fun i => subst c₀ (𝓛.ρ i))
  etale : ∃ p, q (nm p) = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
    else w021680 c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det
  span : ∃ p, q (nm p) = (Matrix.of fun i j => Sum.elim ((w426520 𝒩.ε x V A ν).A (.inl i))
    ((w426520 𝒩.ε x V A ν).ν (.inl i)) (𝒩.span j)).det
  w839306 : ∀ f, (𝒩.w667821 f).w225876 W
  w368697 : ∀ f, (∃ p, q (nm p) = (𝒩.w667821 f).v929462 (w426520 𝒩.ε x V A ν)) ∧
    ∀ i, ∃ p, q (nm p) = (𝒩.w667821 f).v408170 (w426520 𝒩.ε x V A ν) i
  classes : ∀ f, (𝒩.classes.β f).1 ∈ Set.range nm ∧ ∀ i μ, 𝒩.classes.z f i = some μ → μ.1 ∈ Set.range nm
  w799957 : ∀ f, v760179 q (𝒩.w667821 f).real (some (𝒩.classes.β f))
      ((𝒩.w667821 f).w464261 (w426520 𝒩.ε x V A ν) D W l') ∧
    ∀ i, v760179 q (𝒩.w667821 f).real (𝒩.classes.z f i) ((𝒩.w667821 f).v493246 (w426520 𝒩.ε x V A ν) i)

def w592935 : Prop := w450958 → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : v963597 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : w851305 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S) (v : Φ → S),
  w195455 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  w482214 (w326601 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) → (∀ φ, IsUnit (v φ)) →
  (∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  (∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, w021680 c z.x (𝓛.ρ i) = 0 ∧ (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) ∧
    IsUnit (eval z.x (v882934 fun i => subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, w021680 c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else w021680 c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det

def w864699 : Prop := w450958 → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : v963597 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : w851305 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  w195455 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  w482214 (w326601 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) → (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l, w021680 c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  (∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧ (∀ a, tangent (z.V · a)) ∧
    (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧ (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, w021680 c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a) = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det

def w025383 : Prop := w450958 → w613565 → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : v963597 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : w851305 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  w195455 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  w482214 (w326601 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) → (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  ∀ f, (𝒩.w667821 f).v703907 z W ∧ v760179 v (𝒩.w667821 f).real (some (𝒩.classes.β f)) ((𝒩.w667821 f).w464261 z D W l') ∧
    ∀ i, v760179 v (𝒩.w667821 f).real (𝒩.classes.z f i) ((𝒩.w667821 f).v493246 z i)

def w193424 {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : v963597 σ r)
  {F : Type} [Field F] (c₀ : 𝓛.γ → F) (ε : Fin s ≃ σ) (W D l' : ℕ)
    (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (span : σ → Fin 𝓛.s ⊕ Fin r') : Set F :=
  let z := w426520 ε x V A ν
  {y | y ≠ 0 ∧ ((∃ k, y = w238639 z k) ∨ y = aeval x (v882934 fun i => subst c₀ (𝓛.ρ i)) ∨
    y = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else w021680 c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det ∨
    y = (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det ∨
    ∃ κ : w289150 σ s 𝓛.s r, κ.v703907 z W ∧ (y = κ.v929462 z ∨ (∃ i, y = κ.v408170 z i) ∨
      y = (κ.w464261 z D W l').1 / (κ.w464261 z D W l').2.1 ∨ ∃ i, y = (κ.v493246 z i).1 / (κ.v493246 z i).2.1))}

def w459132 : Prop := w450958 → ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ'] (s r r' g D W l' : ℕ)
  (𝓛 : v963597 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (ε : Fin s ≃ σ) (c' : γ' → F) (x : σ ⊕ Fin r → F) V A (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
  (span : σ → Fin 𝓛.s ⊕ Fin r'), 𝓛.v074912 g → w588642 𝓛 c₀ x V A → r' ≤ card σ →
  (∀ b l, w913216 g (Sum.elim c' x) (ν b l)) →
  let P := w193424 𝓛 c₀ ε W D l' x V A ν span
  P.Finite ∧ P.ncard ≤ w888162 (card σ + r) 𝓛.s W ∧
    ∀ y ∈ P, w913216 (w085921 (card σ + r) g W D l') (Sum.elim (Sum.elim c₀ c') x) y

def w524929 : Prop := ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : v963597 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (c' : γ' → F)
  (x : σ ⊕ Fin r → F) V A, 𝓛.v074912 g → w588642 𝓛 c₀ x V A → (∀ i, v992012 g (w605736 𝓛 γ' i)) ∧
    w991101 (Finset.univ.map (𝓛.e.trans (Function.Embedding.inl)))
      (fun i => subst (Sum.elim c₀ c') (w605736 𝓛 γ' i)) x

def w995937 : Prop := ∀ (σ γ' γ Φ ψ Ψ : Type) [Fintype σ] [DecidableEq σ] [Fintype Ψ]
  (s r r' δ g e W D l' : ℕ) (𝓛 : v963597 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : w851305 σ s 𝓛.s r r' Φ ψ) (𝓜 : v827334 γ 𝓛.s Φ Unit)
  (I : Ideal (MvPolynomial γ ℤ)) (c' : γ' → F) (w874362 : 𝓛.γ ⊕ γ' → γ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (num den : Ψ → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)
  (co : σ ⊕ Fin r → Φ) (sym : Ψ → Φ), w072041 𝓜 I → q ∘ co = x →
  w195455 𝓛 c₀ 𝒩 δ g W D l' x V A ν q (Sum.elim co sym) →
  (∀ f, v992012 e (num f) ∧ v992012 e (den f) ∧ w021680 (Sum.elim c₀ c') x (den f) ≠ 0 ∧
    w021680 (Sum.elim c₀ c') x (den f) * q (sym f) = w021680 (Sum.elim c₀ c') x (num f)) →
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin 𝓛.s → S) (Θ : S) (v : Φ → S), w094771 I c → w884527 𝓜 c T Θ v →
    (∀ i, v (co (.inl (𝓛.e i))) = T i) →
    (∀ f, IsUnit (w021680 (c ∘ w874362) (v ∘ co) (den f)) ∧
      v (sym f) * w021680 (c ∘ w874362) (v ∘ co) (den f) = w021680 (c ∘ w874362) (v ∘ co) (num f)) →
    (∀ h, v992012 (2 * (w326601 (card σ + r) g W D l' + 1) * (card Ψ * e + 1)) h →
      w021680 (Sum.elim c₀ c') x h = 0 → w021680 (c ∘ w874362) (v ∘ co) h = 0) →
    𝒩.w323743 𝓛 δ D W l' (c ∘ w874362 ∘ Sum.inl) T v

def w616800 : Prop := w319058 → w344055 → w613565 → w555524 → w103119 →
  w459132

def w940377 : Prop := w450958 → w805625 → w592935 → w864699 → w025383 → w613565 →
  w995937

def w772428 : Prop := w524929 → w459132 → w788669 → w103119 → w995937 → w964574 →
  w055664

end w439130.v274497.v827334
