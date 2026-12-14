import P.M25056

section

noncomputable section
namespace w403962.w820376.v477383
open w439130 MvPolynomial w439130.V w439130.V.w618655 w820376.w057328 w820376.w552837
open Fintype (card)

structure w195455 {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : v963597 σ r)
    (𝒩 : w851305 σ s 𝓛.s r r' Φ ψ) (δ g W D l' : ℕ) (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ)
    (nm : Ξ → Φ) : Prop where
  size : 𝓛.v074912 g
  degree : ∀ i, (w408800.v126221.subst 𝓛.c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ
  point : 𝓛.w588642 x V A
  normal : ∀ b, 𝓛.w718181 x (ν b)
  names : 𝒩.name.map (fun o => o.elim 0 q) = w426520 𝒩.ε x V A ν
  named : ∀ k φ, w238639 𝒩.name k = some φ → φ ∈ Set.range nm
  jacobian : ∃ p, q (nm p) = aeval x (v882934 fun i => w408800.v126221.subst 𝓛.c (𝓛.ρ i))
  etale : ∃ p, q (nm p) = (Matrix.of fun i j =>
    if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0) else w002467 𝓛.c (x ∘ .inl)
    (pderiv (.inr j) (𝓛.R i))).det
  span : ∃ p, q (nm p) = (Matrix.of fun i j => Sum.elim ((w426520 𝒩.ε x V A ν).A (.inl i))
    ((w426520 𝒩.ε x V A ν).ν (.inl i)) (𝒩.span j)).det
  w839306 : ∀ f, (𝒩.w667821 f).w225876 W
  w368697 : ∀ f, (∃ p, q (nm p) = (𝒩.w667821 f).v929462 (w426520 𝒩.ε x V A ν)) ∧
    ∀ i, ∃ p, q (nm p) = (𝒩.w667821 f).v408170 (w426520 𝒩.ε x V A ν) i
  classes : ∀ f, (𝒩.classes.β f).1 ∈ Set.range nm ∧ ∀ i μ, 𝒩.classes.z f i = some μ →
      μ.1 ∈ Set.range nm
  w799957 : ∀ f, v760179 q (𝒩.w667821 f).real (some (𝒩.classes.β f))
      ((𝒩.w667821 f).w464261 (w426520 𝒩.ε x V A ν) D W l') ∧
    ∀ i, v760179 q (𝒩.w667821 f).real (𝒩.classes.z f i)
        ((𝒩.w667821 f).v493246 (w426520 𝒩.ε x V A ν) i)

def w592935 : Prop := w450958 →
    ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : v963597 σ r) (𝒩 : w851305 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S)
  (v : Φ → S),
  w195455 𝓛 𝒩 δ g W D l' x V A ν q nm →
  w482214 (w326601 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  (∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  (∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, w002467 c z.x (𝓛.ρ i) = 0 ∧ (w408800.v126221.subst c (𝓛.ρ i)).totalDegree ≤
        2 ^ δ) ∧
    IsUnit (eval z.x (v882934 fun i => w408800.v126221.subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, w002467 c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else w002467 c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det

def w864699 : Prop := w450958 → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : v963597 σ r) (𝒩 : w851305 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  w195455 𝓛 𝒩 δ g W D l' x V A ν q nm →
  w482214 (w326601 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l,
      w002467 c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  (∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧
    (∀ a, tangent (z.V · a)) ∧ (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧
      (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l,
          w002467 c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a)
              = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det

def w025383 : Prop := w450958 → w613565 →
    ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : v963597 σ r) (𝒩 : w851305 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  w195455 𝓛 𝒩 δ g W D l' x V A ν q nm →
  w482214 (w326601 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  ∀ f, (𝒩.w667821 f).v703907 z W ∧ v760179 v (𝒩.w667821 f).real (some (𝒩.classes.β f))
    ((𝒩.w667821 f).w464261 z D W l') ∧ ∀ i, v760179 v (𝒩.w667821 f).real (𝒩.classes.z f i)
        ((𝒩.w667821 f).v493246 z i)

end w403962.w820376.v477383
