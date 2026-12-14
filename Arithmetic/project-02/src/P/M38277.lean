import P.M32220
import P.M79455

noncomputable section

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

section Linear
variable {k V V' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

def box (U : Submodule k V) (U' : Submodule k V') : Submodule k (V ⊗[k] V') :=
  Submodule.map₂ (TensorProduct.mk k V V') U U'

variable (k) in
def w903181 (A : Set V) (A' : Set V') : AddSubgroup (V ⊗[k] V') :=
  .closure (Set.image2 (fun v v' => v ⊗ₜ[k] v') A A')

def v142819 (ν : V → ℝ≥0) (W : Submodule k V) : Set V := {v | v ∈ W ∧ ν v ≤ 1}

def w145199 (b : Valuation k ℝ≥0) (ν : V → ℝ≥0) (ν' : V' → ℝ≥0) (W : Submodule k V) (W' : Submodule k V') :
    V ⊗[k] V' → ℝ≥0 := v386819 b (Set.image2 (fun v v' => v ⊗ₜ[k] v') (v142819 ν W) (v142819 ν' W'))

end Linear

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def w656176 (D : Derivation k F F) (i : ℕ) : F ⊗[k] F →ₗ[k] F :=
  LinearMap.mul' k F ∘ₗ LinearMap.lTensor F ((D : F →ₗ[k] F) ^ i)

def w684590 (D : Derivation k F F) (i : ℕ) : Submodule k (F ⊗[k] F) := ⨅ j < i, LinearMap.ker (w656176 D j)

def w744042 (X : Frame k F) (a b : ℤ) (i : ℕ) : Submodule k (F ⊗[k] F) := box (X.R a 0) (X.R b 0) ⊓ w684590 X.D i

def v807956 (P : w877358 k F) (n : ℤ) : Submodule k F := .span k {f | P.v494659 n f}

def w179268 (X : Frame k F) (a b : ℤ) (i : ℕ) : Prop :=
  ∀ e ∈ box ⊤ (X.R b 0) ⊓ w684590 X.D i, e ∈ Submodule.span F (w744042 X a b i : Set (F ⊗[k] F))

def v359527 (X : Frame k F) (a b : ℤ) (i : ℕ) : Prop := (w744042 X a b i).map (w656176 X.D i) = X.R (a + b + i) 0

def w269520 (y : w877358 k F) (d : Derivation ℤ k k) (a : Derivation ℤ F F) : Prop :=
  w076961 d a ∧ y.v121985 (a y.v901826) = -1 ∧ ∀ P : w877358 k F, P ≠ y → P.v494659 0 (a P.v901826)

def w623087 (b : Valuation k ℝ≥0) (m : Valuation F ℝ≥0) (ξ : F) (ρ : ℝ≥0) (n : ℕ) : Set F :=
  {a | ∃ α : ℤ →₀ k, (∀ j, b (α j) ≤ ρ ^ j.natAbs) ∧ m (a - α.sum fun j e => e • ξ ^ j) ≤ ρ ^ n}

def w112121 (X : Frame k F) (b : Valuation k ℝ≥0) (a a' : ℤ) (i : ℕ) : Set (F ⊗[k] F) :=
  {s | s ∈ w903181 k (v142819 (w460837 X a b) (X.R a 0)) (v142819 (w460837 X a' b) (X.R a' 0)) ∧ s ∈ w684590 X.D i}

def w630835 (X : Frame k F) (b : Valuation k ℝ≥0) (a a' : ℤ) (i : ℕ) : ℝ := drop (w460837 X (a + a' + i) b)
  (v687809 (w145199 b (w460837 X a b) (w460837 X a' b) (X.R a 0) (X.R a' 0)) (w656176 X.D i) (w744042 X a a' i)) (X.R (a + a' + i) 0)

structure w779231 (X : Frame k F) (b : Valuation k ℝ≥0) (a a' : ℤ) (i : ℕ) {r : ℕ} (e : Fin r → F)
    (c : Fin r → k) : Prop where
  span : Submodule.span k (Set.range e) = X.R (a + a' + i) 0
  on : w430315 b (w460837 X (a + a' + i) b) e
  size : ∀ l, c l ≠ 0 ∧ b (c l) ≤ 1
  lead : ∀ l, ∃ s ∈ w112121 X b a a' i, w656176 X.D i s = c l • e l

structure v398232 (X : Frame k F) where
  Φ : Type
  G : Type
  [w738216 : Field Φ]
  [w403814 : Field G]
  [w962665 : Algebra k Φ]
  [w944036 : Algebra k G]
  [alg : Algebra Φ G]
  [w719260 : IsScalarTower k Φ G]
  [w482450 : w030724 Φ G]
  i : F →ₐ[k] Φ
  j : F →ₐ[k] G
  Y : Frame Φ G
  w363672 : ∀ c : Φ, ∃ p : Polynomial F, p ≠ 0 ∧ p.eval₂ i.toRingHom c = 0
  w858492 : w236986 Φ G = w236986 k F
  inj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k Φ G) j)
  frame : Y.x = j X.x ∧ ∀ f, Y.D (j f) = j (X.D f)
  w683356 : ∀ P' : w877358 Φ G, (∃ P : w877358 k F, ∀ f, P'.v121985 (j f) = P.v121985 f) ∨ ∀ f, P'.v494659 0 (j f)
  above : ∀ P : w877358 k F, ∃! P' : w877358 Φ G, ∀ f, P'.v121985 (j f) = P.v121985 f
  w107538 : ∀ (d : Derivation ℤ k k) (a : Derivation ℤ F F), w076961 d a →
    ∃ (a' : Derivation ℤ Φ Φ) (A : Derivation ℤ G G), w076961 a' A ∧ (∀ f, a' (i f) = i (a f)) ∧ ∀ f, A (j f) = j (a f)

attribute [instance] v398232.w738216 v398232.w403814 v398232.w962665 v398232.w944036 v398232.alg v398232.w719260 v398232.w482450

namespace v398232
variable {X : Frame k F} (Q : v398232 X)

def ι : F ⊗[k] F →ₐ[k] Q.G := Algebra.TensorProduct.productMap ((IsScalarTower.toAlgHom k Q.Φ Q.G).comp Q.i) Q.j

def w652623 (P' : w877358 Q.Φ Q.G) (P : w877358 k F) : Prop := ∀ f, P'.v121985 (Q.j f) = P.v121985 f

def w345138 (P' : w877358 Q.Φ Q.G) : Prop := ∀ f, P'.v494659 0 (Q.j f)

def v976404 (Δ : w877358 Q.Φ Q.G) : Prop := Q.w345138 Δ ∧ ∀ f, Δ.val (Q.j f) = Q.i f

def w632332 (a : Derivation ℤ F F) (a' : Derivation ℤ Q.Φ Q.Φ) (A : Derivation ℤ Q.G Q.G) : Prop :=
  w076961 a' A ∧ (∀ f, a' (Q.i f) = Q.i (a f)) ∧ ∀ f, A (Q.j f) = Q.j (a f)

def v810589 (Δ : w877358 Q.Φ Q.G) (a b : ℤ) (i : ℕ) : Prop := ∀ P' : w877358 Q.Φ Q.G, ∃ s ∈ w744042 X a b i, s ≠ 0 ∧
  P'.v121985 (Q.ι s) + (b • Q.Y.K + -Finsupp.single Δ (i : ℤ) : v211053 Q.Φ Q.G) P' = 0

end v398232

def w380643 (p : ∀ (k V V' : Type) [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'], Prop) :
    Prop := ∀ (k V V' : Type) [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'], p k V V'

def w843312 (p : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F], Frame k F → Prop) : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] (X : Frame k F), p k F X

def w607266 (p : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] (X : Frame k F), v398232 X → Prop) :
    Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] (X : Frame k F), 2 ≤ w236986 k F →
  ∀ Q : v398232 X, p k F X Q

end w439130.w902588.v878938
