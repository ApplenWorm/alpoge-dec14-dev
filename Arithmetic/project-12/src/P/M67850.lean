import Mathlib

noncomputable section
namespace w439130.w469703
open Classical

abbrev Γ := WithZero (Multiplicative (ℝ ×ₗ ℤ))

def w553964 (γ : Γ) : ℝ := if h : γ = 0 then 0 else (ofLex (Multiplicative.toAdd (WithZero.unzero h))).1
def w875373 (γ : Γ) : ℤ := if h : γ = 0 then 0 else -(ofLex (Multiplicative.toAdd (WithZero.unzero h))).2

variable (p : ℕ) (K F : Type) [Field K] [Field F] [Algebra K F]

structure v090508 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) : Prop where
  add : ∀ g h, w (δ (g + h) - δ g - δ h) ≤ w p * max (w g) (w h)
  mul : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w p * (w g * w h)
  prime : w (δ p - p) ≤ w p * w p

structure v895175 (D : Derivation K F F) where
  w579066 : Valuation F Γ
  δ0 : F → F
  Dir : Type
  w : Dir → Valuation F Γ
  δ : Dir → F → F
  small : w579066 p < 1
  w342915 : ∀ g, w875373 (w579066 g) = 0
  size : ∀ d g, w553964 (w d g) = w553964 (w579066 g)
  const : ∀ d (c : K), w875373 (w d (algebraMap K F c)) = 0
  scale : ∀ g, ∃ c : K, w579066 g = w579066 (algebraMap K F c)
  value : ∀ d g, w d g ≤ 1 → ∃ c : K, w d (g - algebraMap K F c) < 1
  fin : ∀ g, {d | w875373 (w d g) ≠ 0}.Finite
  sum : ∀ g, ∑ᶠ d, w875373 (w d g) = 0
  regular : ∀ g, (∀ d, w d g ≤ 1) → ∃ c : K, w579066 (g - algebraMap K F c) < 1
  w121116 : v090508 p w579066 δ0
  ap : ∀ d, v090508 p (w d) (δ d)
  compat : ∀ d, ∃ φ : F, ∀ g, w579066 (δ d g - δ0 g - φ * D g) ≤ w579066 p * w579066 g

variable {p K F} {D : Derivation K F F}

def v895175.v801307 (S : v895175 p K F D) : Prop :=
  ∃ s : F, (∀ P : Polynomial K, S.w579066 (Polynomial.aeval s P) =
      P.support.sup fun n => S.w579066 (algebraMap K F (P.coeff n))) ∧
    ∀ g, g ≠ 0 → ∃ P Q : Polynomial K, S.w579066 (g - Polynomial.aeval s P / Polynomial.aeval s Q) < S.w579066 g

def v895175.v810589 (S : v895175 p K F D) (base : Set F) (d : S.Dir) : Prop :=
  ∃ R : Subalgebra K F, (∀ g ∈ base, g ∈ R ∧ g⁻¹ ∈ R) ∧
    ∀ g ∈ R, D g ∈ R ∧ S.δ d g ∈ R ∧ 0 ≤ w875373 (S.w d g)

def v895175.v728938 (S : v895175 p K F D) (w982453 : Set F) (n : ℤ) (d : S.Dir) : Prop :=
  ∃ u : Valuation F Γ, (∀ g, w553964 (u g) = 0) ∧ (∀ c : K, w875373 (u (algebraMap K F c)) = 0) ∧
    (∀ g, D g ≠ 0 → (0 ≤ w875373 (u g) → n ≤ w875373 (u (D g))) ∧ n - 1 ≤ w875373 (u (D g)) - w875373 (u g)) ∧
    (∀ g, u (S.δ d g) ≤ u g) ∧
    ∀ g ∈ w982453, w875373 (S.w d g) = w875373 (u g) ∧ (S.w d g ≤ 1 → u g ≤ 1)

variable (p K F D)

structure Complex (base : Set F) (w982453 : (F → F) → Set F) where
  V : Type
  finite : Finite V
  root : V
  S : V → v895175 p K F D
  Edge : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  symm : ∀ e e', Edge e e' → Edge e' e
  kinds : ∀ x d, (∃ e', Edge ⟨x, d⟩ e') ∨ (S x).v810589 base d ∨
    ∃ n : ℤ, 0 ≤ n ∧ (S x).v728938 (w982453 ((S x).δ d)) n d
  edge : ∀ e e', Edge e e' → (S e.1).δ e.2 = (S e'.1).δ e'.2 ∧ ∃ len : ℝ, 0 < len ∧
    ∀ g ∈ w982453 ((S e.1).δ e.2), w875373 ((S e'.1).w e'.2 g) = -w875373 ((S e.1).w e.2 g) ∧
      w553964 ((S e'.1).w e'.2 g) = w553964 ((S e.1).w e.2 g) - len * w875373 ((S e.1).w e.2 g) ∧
      ((S e.1).w e.2 g ≤ 1 ↔ (S e'.1).w e'.2 g ≤ 1)
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Edge ⟨y, d⟩ ⟨z, d'⟩) root x

variable {p K F D}

structure Complex.w796188 {base : Set F} {w982453 : (F → F) → Set F} (C : Complex p K F D base w982453)
    (R : Subalgebra K F) where
  up : ∀ x, (C.S x).Dir
  height : C.V → ℕ
  w129731 : ∀ x, (C.S x).v801307
  top : (C.S C.root).v728938 (w982453 ((C.S C.root).δ (up C.root))) 2 (up C.root)
  parent : ∀ x, x ≠ C.root → ∃ y d, d ≠ up y ∧ C.Edge ⟨x, up x⟩ ⟨y, d⟩ ∧ height x < height y
  child : ∀ x d e', d ≠ up x → C.Edge ⟨x, d⟩ e' → e'.2 = up e'.1 ∧ height e'.1 < height x
  w652607 : ∀ x e', C.Edge ⟨x, up x⟩ e' → e'.2 ≠ up e'.1
  poly : ∀ x, ∀ g ∈ R, D g ∈ R ∧ (C.S x).δ0 g ∈ R ∧
    ∀ d, (C.S x).δ d g ∈ R ∧ (d ≠ up x → 0 ≤ w875373 ((C.S x).w d g))

def w111896 (N : ℕ) (L : List F) : Set F :=
  {g | ∃ e : Fin L.length → ℤ, (∀ i, |e i| ≤ N) ∧ g = ∏ i, L.get i ^ e i}

def w553869 : Prop := ∀ (p : ℕ) [Fact p.Prime], ∃ l : PadicAlgCl p → PadicAlgCl p,
  (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : PadicAlgCl p)‖) ∧
  (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖) ∧
  ‖l p - 1‖ ≤ ‖(p : PadicAlgCl p)‖

def v084879 : Prop := ∀ (p : ℕ) [Fact p.Prime],
  ∃ D : Derivation (PadicAlgCl p) (RatFunc (PadicAlgCl p)) (RatFunc (PadicAlgCl p)), D RatFunc.X = 1 ∧
  ∀ (base : Set (RatFunc (PadicAlgCl p))) (w982453 : (_ → _) → Set (RatFunc (PadicAlgCl p))),
    base.Finite → (∀ δ, (w982453 δ).Finite) →
    ∃ C : Complex p (PadicAlgCl p) (RatFunc (PadicAlgCl p)) D base w982453,
      Nonempty (C.w796188 (Algebra.adjoin (PadicAlgCl p) {RatFunc.X}))

def w445758 : Prop := w553869 → v084879

def w799576 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
  [Algebra K F] (w : Valuation F Γ) (δ : F → F) (n : ℕ) (a : Fin n → F), Odd p → w p < 1 → v090508 p w δ →
  ∑ i, a i ^ p = 0 →
  w (∑ i, a i ^ (p - 1) * δ (a i) - (∑ i, a i) ^ p / p) ≤ w p * (Finset.univ.sup fun i => w (a i)) ^ p

def w512854 : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharZero F] (w : Valuation F Γ)
  (δ : F → F) (s : F), Odd p → w p < 1 → v090508 p w δ → w s < 1 →
  w (δ (1 + (s - 1) ^ p) / p - (s - 1) ^ (p - 1) * δ s - (1 + (s - 1) ^ p - s ^ p) / p) ≤
    max (w (1 + (s - 1) ^ p)) (w p * w s)

def w523437 : Prop := w799576 ∧ w512854

end w439130.w469703
