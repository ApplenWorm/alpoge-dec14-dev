module
public import P.M53298

@[expose] public section

noncomputable section
namespace w439130.V.w564828
open NumberField Module w351061 Filter Matrix

structure w946322 (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)] :
    Type 1 where
  L : Type
  [field : Field L]
  [charZero : CharZero L]
  val : ∀ i, L → F i
  val_one : ∀ᶠ i in U, val i 1 = 1
  val_add : ∀ x y, ∀ᶠ i in U, val i (x + y) = val i x + val i y
  val_mul : ∀ x y, ∀ᶠ i in U, val i (x * y) = val i x * val i y
  bounded : ∀ x, ∃ C : ℝ, ∀ᶠ i in U, ht (val i x) ≤ C * J i
  complete : ∀ (a : ∀ i, F i) (C : ℝ), (∀ᶠ i in U, ht (a i) ≤ C * J i) → ∃ x, ∀ᶠ i in U, val i x = a i

attribute [instance] w946322.field w946322.charZero

def w946322.v665907 {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (𝔸 : w946322 U J F) (x : 𝔸.L) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ i in U, ht (𝔸.val i x) ≤ ε * J i

def w440787 (w : Option Nat.Primes) (x : ℚ) : ℝ := w.elim |(x : ℝ)| fun q => (padicNorm q x : ℚ)

structure w192698 : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  𝔸 : w946322 U J fun _ => ℚ
  E : ℕ → Finset Nat.Primes
  η : ℝ
  mass : ∀ᶠ i in U, ∑ q ∈ E i, Real.log (q : ℕ) ≤ η * J i

structure w156643 (𝒮 : w192698) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  ι : K →+* 𝒮.𝔸.L
  κ : IntermediateField ℚ K
  mem_iff : ∀ x, x ∈ κ ↔ 𝒮.𝔸.v665907 (ι x)
  w069986 : ∀ y, 𝒮.𝔸.v665907 y → ∃ x, ι x = y
  fg : (⊤ : IntermediateField κ K).FG
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  D : Fin s → Derivation ℚ K K
  vertical : ∀ i, ∀ x ∈ κ, D i x = 0
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0

attribute [instance] w156643.field w156643.charZero

namespace w156643
variable {𝒮 : w192698} (X : w156643 𝒮)

def w302273 (Φ : Finset X.K) : Prop :=
  (∀ f ∈ Φ, f ≠ 0) ∧ ∀ i, X.T i ∈ Φ ∧ 1 + X.T i ∈ Φ ∧ 1 + (X.T i)⁻¹ ∈ Φ

def w806907 (i : ℕ) (w : Option Nat.Primes) (f : X.K) : Prop :=
  ∀ q, w = some q → q ∉ 𝒮.E i → w440787 w (𝒮.𝔸.val i (X.ι f)) = 1

def w628129 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (f : X.K) : Fin r → 𝒮.𝔸.L := fun a => X.ι (v a f / f)

def w497895 {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) (i : ℕ) (w : Option Nat.Primes) : ℝ :=
  ⨆ f : {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.w806907 i w (f k)},
    w440787 w (𝒮.𝔸.val i (Matrix.of fun a k => m (f.1 k) a).det)

def w907786 {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) : ℝ :=
  limsup (fun i => (∑ᶠ w, Real.log (X.w497895 Φ m i w)) / 𝒮.J i) 𝒮.U

def w199237 {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) (a : Fin r) (μ : ℝ) : Prop :=
  ∀ᶠ i in 𝒮.U, ∀ w, ∀ f ∈ Φ, X.w806907 i w f →
    w440787 w (𝒮.𝔸.val i (m f a)) ≤ w.elim (Real.exp (μ * 𝒮.J i)) fun _ => 1

def w794445 {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) (μ : ℝ) : Prop :=
  ∃ e : Matrix (Fin r) (Fin r) 𝒮.𝔸.L, e.det ≠ 0 ∧ ∀ a, X.w199237 Φ (fun f => e *ᵥ X.w628129 v f) a μ

def w026923 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v

def w901989 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  X.w026923 v ∧ ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span X.K (Set.range v)

def w481695 {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) : ℝ :=
  X.w907786 Φ (X.w628129 X.D) - X.w907786 Φ (X.w628129 v)

def w465757 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  ∃ (b : ℕ) (t : Fin b → X.K), b + r = X.s ∧ AlgebraicIndependent X.κ t ∧ ∀ a k, v a (t k) = 0
end w156643

def w188345 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)], Tendsto J U atTop → Nonempty (w946322 U J F)

def w605869 : Prop := ∀ 𝒮 : w192698, (∀ y : Finset 𝒮.𝔸.L, ∃ X : w156643 𝒮,
    X.ι.fieldRange = Subfield.closure ({x | 𝒮.𝔸.v665907 x} ∪ y)) ∧ ∀ X : w156643 𝒮, X.w901989 X.D

open Classical in
def w838243 : Prop := ∀ (𝒮 : w192698) (X : w156643 𝒮) (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β, w693344 X.D (ξ β) ≠ 0) → ∀ ε > (0 : ℝ), ∀ᶠ i in 𝒮.U, ∀ b : Option Nat.Primes → B,
    ∑ᶠ w, (Real.log (w440787 w (𝒮.𝔸.val i (X.ι (w693344 X.D (ξ (b w)))))) -
      w.elim 0 fun q => if ∃ k, w440787 w (𝒮.𝔸.val i (X.ι (ξ (b w) k))) ≠ 1 then Real.log (q : ℕ) else 0) ≤ ε * 𝒮.J i

def w316587 : Prop := ∀ (𝒮 : w192698) (X : w156643 𝒮) (Φ Φ' : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.w302273 Φ → X.w302273 Φ' → Φ ⊆ Φ' → X.w026923 v → X.w481695 Φ v ≤ X.w481695 Φ' v

def w248512 : Prop := ∀ (𝒮 : w192698) (X : w156643 𝒮) (Φ : Finset X.K) (r : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (lam : ℝ), 0 < lam → X.w302273 Φ → X.w901989 v →
    (∀ Φ', X.w302273 Φ' → Φ ⊆ Φ' → X.w794445 Φ' v (-lam)) → X.w465757 v

def w501200 : Prop := ∀ (𝒮 : w192698) (X : w156643 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.w302273 Φ → X.w026923 v → X.w465757 v → X.w481695 Φ v ≤ 𝒮.η

def w139311 : Prop := ∀ (𝒮 : w192698) (X : w156643 𝒮) (Φ : Finset X.K), X.w302273 Φ →
  ∀ ε > (0 : ℝ), X.w794445 Φ X.D (𝒮.η + ε)

def w949818 : Prop := w866641 → v477383 {1} → w838243

end w439130.V.w564828
