import P.M25236
import P.M04379

noncomputable section
namespace w439130.v274497.v827334
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492 w439130.One w439130.V.v621234
open w439130.V.w214750.v126221 (subst)
open w439130.w966260.Core (v827334)
open Fintype (card)
open w439130.v262029.w988133.v477383

def w319058 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : v963597 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F}
  (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), 𝓛.v074912 g →
      w588642 𝓛 c₀ x V A →
  ∀ l, (∀ i, w913216 (w023100 (card σ + r) g) (Sum.elim c₀ x) (V i l)) ∧
    ∀ k, w913216 (w023100 (card σ + r) g) (Sum.elim c₀ x) (A k l)

def w788669 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s' r' : ℕ) {F : Type} [Field F]
  (A : Matrix (Fin s') σ F)
  (ν : Matrix (Fin r') σ F), (∀ z : σ → F, ∃ y y', z = Matrix.vecMul y A + Matrix.vecMul y' ν) →
  ∃ span : σ → Fin s' ⊕ Fin r', (Matrix.of fun i j =>
      Sum.elim (fun a => A a i) (fun b => ν b i) (span j)).det ≠ 0

def w442852 : Prop := w450958 → w199437 → w319058

structure w195455 {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : v963597 σ r)
  {F : Type} [Field F] (c₀ : 𝓛.γ → F)
    (𝒩 : w851305 σ s 𝓛.s r r' Φ ψ) (δ g W D l' : ℕ) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F)
    (nm : Ξ → Φ) : Prop where
  size : 𝓛.v074912 g
  degree : ∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ
  point : w588642 𝓛 c₀ x V A
  normal : ∀ b, w718181 𝓛 c₀ x (ν b)
  names : 𝒩.name.map (fun o => o.elim 0 q) = w426520 𝒩.ε x V A ν
  named : ∀ k φ, w238639 𝒩.name k = some φ → φ ∈ Set.range nm
  jacobian : ∃ p, q (nm p) = aeval x (v882934 fun i => subst c₀ (𝓛.ρ i))
  etale : ∃ p, q (nm p) = (Matrix.of fun i j =>
      if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
    else w021680 c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det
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
  (s r r' δ g W D l' : ℕ) (𝓛 : v963597 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : w851305 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S)
  (v : Φ → S),
  w195455 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  w482214 (w326601 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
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
  w482214 (w326601 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l,
      w021680 c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  (∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧
      (∀ a, tangent (z.V · a)) ∧
    (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧ (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, w021680 c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a) = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det

def w025383 : Prop := w450958 → w613565 →
    ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : v963597 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : w851305 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  w195455 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  w482214 (w326601 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  ∀ f, (𝒩.w667821 f).v703907 z W ∧ v760179 v (𝒩.w667821 f).real (some (𝒩.classes.β f))
      ((𝒩.w667821 f).w464261 z D W l') ∧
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
      y = (κ.w464261 z D W l').1 / (κ.w464261 z D W l').2.1 ∨ ∃ i, y =
          (κ.v493246 z i).1 / (κ.v493246 z i).2.1))}

def w459132 : Prop := w450958 → ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ']
    (s r r' g D W l' : ℕ)
  (𝓛 : v963597 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (ε : Fin s ≃ σ) (c' : γ' → F) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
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
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F)
  (num den : Ψ → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)
  (co : σ ⊕ Fin r → Φ) (sym : Ψ → Φ), w072041 𝓜 I → q ∘ co = x →
  w195455 𝓛 c₀ 𝒩 δ g W D l' x V A ν q (Sum.elim co sym) →
  (∀ f, v992012 e (num f) ∧ v992012 e (den f) ∧ w021680 (Sum.elim c₀ c') x (den f) ≠ 0 ∧
    w021680 (Sum.elim c₀ c') x (den f) * q (sym f) = w021680 (Sum.elim c₀ c') x (num f)) →
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin 𝓛.s → S) (Θ : S) (v : Φ → S), w094771 I c →
      w884527 𝓜 c T Θ v →
    (∀ i, v (co (.inl (𝓛.e i))) = T i) →
    (∀ f, IsUnit (w021680 (c ∘ w874362) (v ∘ co) (den f)) ∧
      v (sym f) * w021680 (c ∘ w874362) (v ∘ co) (den f) = w021680 (c ∘ w874362) (v ∘ co) (num f)) →
    (∀ h, v992012 (2 * (w326601 (card σ + r) g W D l' + 1) * (card Ψ * e + 1)) h →
      w021680 (Sum.elim c₀ c') x h = 0 → w021680 (c ∘ w874362) (v ∘ co) h = 0) →
    𝒩.w323743 𝓛 δ D W l' (c ∘ w874362 ∘ Sum.inl) T v

def w616800 : Prop := w319058 → w344055 → w613565 → w555524 →
    w103119 →
  w459132

def w940377 : Prop := w450958 → w805625 → w592935 → w864699 → w025383 →
    w613565 →
  w995937

def w772428 : Prop := w524929 → w459132 → w788669 → w103119 →
    w995937 → w964574 →
  w055664

end w439130.v274497.v827334

end

noncomputable section
namespace w439130.v274497.v827334
open w439130.v262029.w988133.v477383
variable {F : Type} [Field F]

namespace w788669

def w581994 {σ : Type} {s' r' : ℕ} (A : Matrix (Fin s') σ F) (ν : Matrix (Fin r') σ F) :
    Fin s' ⊕ Fin r' → σ → F :=
  Sum.elim (fun a => A a) (fun b => ν b)

theorem w491831 {σ : Type} [Fintype σ] {s' r' : ℕ} (A : Matrix (Fin s') σ F)
    (ν : Matrix (Fin r') σ F) (h : ∀ z : σ → F, ∃ y y', z =
        Matrix.vecMul y A + Matrix.vecMul y' ν) :
    Submodule.span F (Set.range (w581994 A ν)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨y, y', rfl⟩ := h z
  refine Submodule.add_mem _ ?_ ?_
  · rw [Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl a, rfl⟩)
  · rw [Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr b, rfl⟩)

end w788669

open w788669 in
theorem w617173 : w788669 := by
  intro σ _ _ s' r' F _ A ν h
  obtain ⟨κ, a, -, w477261, hli⟩ := exists_linearIndependent' F (w581994 A ν)
  have htop : ⊤ ≤ Submodule.span F (Set.range (w581994 A ν ∘ a)) := by
    rw [w477261, w491831 A ν h]
  let e : σ ≃ κ := (Pi.basisFun F σ).indexEquiv (Module.Basis.mk hli htop)
  refine ⟨a ∘ e, ?_⟩
  have hcol : LinearIndependent F
      (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) ((a ∘ e) j)).col := by
    have : (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) ((a ∘ e) j)).col =
        (w581994 A ν ∘ a) ∘ e := by
      funext j i
      simp only [Matrix.col_apply, Matrix.of_apply, Function.comp_apply, w581994]
      cases a (e j) <;> rfl
    rw [this]
    exact hli.comp e e.injective
  exact (Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_cols_iff_isUnit.1 hcol) |>.ne_zero

end w439130.v274497.v827334

end

noncomputable section
namespace w439130.v274497.v827334
open MvPolynomial w439130.V w439130.V.w618655 w439130.One
open Fintype (card)
open w439130.v262029.w988133.v477383
variable {F : Type} [Field F]

namespace w025383

private theorem w586498 (hB : w450958) {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ}
    (h : g ≤ g')
    (hP : v992012 g P) : v992012 g' P :=
  (hB τ τ g g' P P).1 h hP

private theorem w721313 (hB : w450958) {τ : Type} (i : τ) :
    v992012 1 (X i : MvPolynomial τ ℤ) :=
  (hB τ τ 0 0 0 0).2.2.1 i

private theorem w002415 (hB : w450958) {τ : Type} (g : ℕ) :
    v992012 g (1 : MvPolynomial τ ℤ) := by
  have h := (hB τ τ g g 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
  rwa [C_1] at h

private theorem w231464 (hB : w450958) {τ : Type} (g : ℕ) :
    v992012 g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

private theorem w237559 {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : w636955 ι s s' r' S)
    (k : v115311 ι s s' r') : w238639 (z.map f) k = f (w238639 z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

private theorem w729905 {ι S : Type} [CommRing S] {s s' r' : ℕ} (z : w636955 ι s s' r' S) :
    (w107888 ι s s' r').map (aeval (R := ℤ) (w238639 z)).toRingHom = z := by
  cases z
  simp [w636955.map, w107888, w238639]

private theorem w743163 (hN : w613565) {σ : Type} [Fintype σ] [DecidableEq σ]
    {s s' r r' : ℕ}
    (κ : w289150 σ s s' r) {R : Type} [CommRing R] (z : w636955 (σ ⊕ Fin r) s s' r' R) (D W l' : ℕ) :
    (∀ i, κ.v408170 z i = aeval (w238639 z) (κ.v408170 (w107888 (σ ⊕ Fin r) s s' r') i)) ∧
      κ.v929462 z = aeval (w238639 z) (κ.v929462 (w107888 (σ ⊕ Fin r) s s' r')) ∧
      (∀ i, κ.v493246 z i = Prod.map (aeval (w238639 z)) (Prod.map (aeval (w238639 z)) id)
        (κ.v493246 (w107888 (σ ⊕ Fin r) s s' r') i)) ∧
      κ.w464261 z D W l' = Prod.map (aeval (w238639 z)) (Prod.map (aeval (w238639 z)) id)
        (κ.w464261 (w107888 (σ ⊕ Fin r) s s' r') D W l') := by
  have h := hN σ s s' r r' D W l' κ _ R (aeval (R := ℤ) (w238639 z)).toRingHom
      (w107888 (σ ⊕ Fin r) s s' r')
  rw [w729905] at h
  exact h

open scoped Classical in
def w544781 {ι Φ Ξ γ : Type} {s s' r' : ℕ} (name : w636955 ι s s' r' (Option Φ)) (nm : Ξ → Φ)
    (k : v115311 ι s s' r') : MvPolynomial (γ ⊕ Ξ) ℤ :=
  if h : ∃ p, w238639 name k = some (nm p) then X (.inr h.choose) else 0

private theorem w711138 (hB : w450958) {ι Φ Ξ γ : Type} {s s' r' : ℕ}
    (name : w636955 ι s s' r' (Option Φ)) (nm : Ξ → Φ) (k : v115311 ι s s' r') :
    v992012 1 (w544781 (γ := γ) name nm k) := by
  unfold w544781
  split_ifs
  exacts [w721313 hB _, w231464 hB 1]

private theorem w141848 {ι Φ Ξ γ R : Type} [CommRing R] {s s' r' : ℕ}
    (name : w636955 ι s s' r' (Option Φ))
    (nm : Ξ → Φ) (w779131 : ∀ k φ, w238639 name k = some φ → φ ∈ Set.range nm) (d : γ → R) (u : Φ → R)
    (k : v115311 ι s s' r') :
    aeval (Sum.elim d (u ∘ nm)) (w544781 name nm k) = w238639 (name.map fun o => o.elim 0 u) k := by
  rw [w237559]
  unfold w544781
  split_ifs with h
  · rw [aeval_X]
    exact (congrArg (fun o => Option.elim o 0 u) h.choose_spec).symm
  · cases hk : w238639 name k with
    | none => simp
    | some φ =>
      obtain ⟨p, rfl⟩ := w779131 k φ hk
      exact absurd ⟨p, hk⟩ h

variable {w812906 γ Ξ S : Type} [CommRing S]

private theorem w164211 {R : Type} [CommRing R] (θ : w812906 → MvPolynomial (γ ⊕ Ξ) ℤ)
    (y : γ ⊕ Ξ → R)
    (e : w812906 → R) (h : ∀ k, aeval y (θ k) = e k) (P : MvPolynomial w812906 ℤ) : aeval y (aeval θ P) =
        aeval e P := by
  rw [show aeval θ P = bind₁ θ P from rfl, aeval_bind₁]
  exact congrArg (aeval · P) (funext h)

private theorem transfer (hB : w450958) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : w812906 → MvPolynomial (γ ⊕ Ξ) ℤ}
    (hθ : ∀ k, v992012 1 (θ k)) {y : γ ⊕ Ξ → F} {w : γ ⊕ Ξ → S} (w596255 : w482214 G y w)
    {w445233 : w812906 → F}
    {w784294 : w812906 → S} (hy : ∀ k, aeval y (θ k) = w445233 k) (hw : ∀ k, aeval w (θ k) = w784294 k)
    {P Q : MvPolynomial w812906 ℤ}
    (hP : v992012 b P) (hQ : v992012 b Q) (o : Option Ξ)
    (h : aeval w445233 Q * o.elim 1 (y ∘ .inr) = aeval w445233 P) :
    aeval w784294 Q * o.elim 1 (w ∘ .inr) = aeval w784294 P := by
  have hP' := (hB w812906 (γ ⊕ Ξ) b 1 P P).2.2.2.2.2.2.2.2.2.2.2.1 hP θ hθ
  have hQ' := (hB w812906 (γ ⊕ Ξ) b 1 Q Q).2.2.2.2.2.2.2.2.2.2.2.1 hQ θ hθ
  have ho : v992012 1 (o.elim 1 (X ∘ .inr) : MvPolynomial (γ ⊕ Ξ) ℤ) := by
    cases o
    exacts [w002415 hB 1, w721313 hB _]
  have hE : v992012 G (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) := by
    have hm := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ Q)
        (o.elim 1 (X ∘ .inr))).2.2.2.2.2.2.1 hQ' ho
    have hn := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ P) 0).2.2.2.2.1 hP'
    have hs := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1 + 1) 1 _ _).2.2.2.2.2.1 hm
      (w586498 hB (Nat.le_succ _) hn)
    exact w586498 hB (by omega) hs
  have w000881 : ∀ {R : Type} [CommRing R] (u : γ ⊕ Ξ → R) (e : w812906 → R), (∀ k, aeval u (θ k) = e k) →
      aeval u (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) =
          aeval e Q * o.elim 1 (u ∘ .inr) - aeval e P := by
    intro R _ u e he
    rw [map_add, map_neg, map_mul, w164211 θ u e he, w164211 θ u e he, ← sub_eq_add_neg]
    cases o <;> simp
  have h0 := w596255 _ hE (by rw [w000881 y w445233 hy, h, sub_self])
  rwa [w000881 w w784294 hw, sub_eq_zero] at h0

private theorem w133960 (hB : w450958) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : w812906 → MvPolynomial (γ ⊕ Ξ) ℤ} (hθ : ∀ k, v992012 1 (θ k)) {y : γ ⊕ Ξ → F} {w : γ ⊕ Ξ → S}
    (w596255 : w482214 G y w) {w445233 : w812906 → F} {w784294 : w812906 → S} (hy : ∀ k, aeval y (θ k) = w445233 k)
    (hw : ∀ k, aeval w (θ k) = w784294 k) {Φ : Type} {q : Φ → F} {v : Φ → S} {nm : Ξ → Φ}
    (hq : ∀ p, y (.inr p) = q (nm p)) (w573381 : ∀ p, w (.inr p) = v (nm p)) (w517334 : Bool)
    (μ : Option (Φ × (Bool × Bool → ℤ))) (hμ : ∀ m, μ = some m → m.1 ∈ Set.range nm)
    (Y : MvPolynomial w812906 ℤ × MvPolynomial w812906 ℤ × ℤ × ℤ) (h₁ : v992012 b Y.1) (h₂ : v992012 b Y.2.1)
    (h : v760179 q w517334 μ (Prod.map (aeval w445233) (Prod.map (aeval w445233) id) Y)) :
    v760179 v w517334 μ (Prod.map (aeval w784294) (Prod.map (aeval w784294) id) Y) := by
  cases μ with
  | none =>
    have h' : aeval w445233 Y.1 = 0 := h
    have := transfer hB hG hθ w596255 hy hw h₁ (w231464 hB b) none
        (by rw [map_zero, zero_mul, h'])
    show aeval w784294 Y.1 = 0
    rw [← this, map_zero, zero_mul]
  | some m =>
    obtain ⟨p, hp⟩ := hμ m rfl
    obtain ⟨hd, he⟩ := h
    refine ⟨?_, he⟩
    have := transfer hB hG hθ w596255 hy hw h₁ h₂ (some p)
      (by show aeval w445233 Y.2.1 * y (.inr p) = _; rw [hq, hp]; exact hd)
    change aeval w784294 Y.2.1 * w (.inr p) = aeval w784294 Y.1 at this
    rwa [w573381, hp] at this

end w025383

open w025383 in
theorem w346697 : w025383 := by
  intro hB hN σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 F _ c₀
    𝒩 x V A ν q nm c v w604799 w596255 hunit z f
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hl := w604799.w839306 f
  obtain ⟨w755944, hbase, w023342, w169087⟩ := w922357 hB σ s 𝓛.s r r' D W l' (𝒩.w667821 f) hs hl
  have hG : 2 * w988167 (card σ + r) W D l' + 2 ≤ w326601 (card σ + r) g W D l' := by
    unfold w326601
    omega
  have hθ := w711138 (γ := 𝓛.γ) hB 𝒩.name nm
  have hy := w141848 𝒩.name nm w604799.named c₀ q
  rw [w604799.names] at hy
  have hw := w141848 𝒩.name nm w604799.named c v
  obtain ⟨w632616, w969394, w958852, w560531⟩ := w743163 hN (𝒩.w667821 f) (w426520 𝒩.ε x V A ν) D W l'
  obtain ⟨w051522, w921553, w617286, w341334⟩ := w743163 hN (𝒩.w667821 f) z D W l'
  have unit : ∀ P, v992012 (w988167 (card σ + r) W D l') P → ∀ p,
      q (nm p) = aeval (w238639 (w426520 𝒩.ε x V A ν)) P → IsUnit (aeval (w238639 z) P) := by
    intro P hP p hp
    have := transfer hB hG hθ w596255 hy hw hP (w002415 hB _) (some p)
        (by rw [map_one, one_mul]; exact hp)
    rw [map_one, one_mul] at this
    rw [← this]
    exact hunit _
  refine ⟨⟨hl, ?_, fun i => ?_⟩, ?_, fun i => ?_⟩
  · obtain ⟨p, hp⟩ := (w604799.w368697 f).1
    rw [w921553]
    exact unit _ hbase p (hp.trans w969394)
  · obtain ⟨p, hp⟩ := (w604799.w368697 f).2 i
    rw [w051522]
    exact unit _ (w755944 i) p (hp.trans (w632616 i))
  · have h := (w604799.w799957 f).1
    rw [w560531] at h
    rw [w341334]
    exact w133960 hB hG hθ w596255 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl)
        (fun _ => rfl) _ _
      (fun m hm => by cases hm; exact (w604799.classes f).1) _ w169087.1 w169087.2 h
  · have h := (w604799.w799957 f).2 i
    rw [w958852] at h
    rw [w617286]
    exact w133960 hB hG hθ w596255 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl)
        (fun _ => rfl) _ _
      ((w604799.classes f).2 i) _ (w023342 i).1 (w023342 i).2 h

end w439130.v274497.v827334

end
