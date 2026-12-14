import P.M22735
import P.M85346

noncomputable section
namespace w439130.w559789
open w439130.w469703 w439130.w057554

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D)

def w198150 (t : F) : Prop := w476491 S.w579066 t ∧ ∀ g, S.w579066 (D g * t) ≤ S.w579066 g * S.w579066 (D t)
def w505239 (X : Set S.Dir) : Prop := ∃ t, w198150 S t ∧ D t ≠ 0 ∧ ∀ g, g ≠ 0 → S.w579066 (D g * t) = S.w579066 g * S.w579066 (D t) →
  ∀ d, w875373 (S.w d g) - 1 ≤ w875373 (S.w d (D g)) ∧ (0 ≤ w875373 (S.w d g) → 0 ≤ w875373 (S.w d (D g))) ∧
    (d ∈ X → w875373 (S.w d g) ≤ w875373 (S.w d (D g)))
def w464291 (q : F → F) (base : Set F) (d : S.Dir) : Prop :=
  ∃ R : Subalgebra K F, (∀ g ∈ base, g ∈ R ∧ g⁻¹ ∈ R) ∧
    ∀ g ∈ R, D g ∈ R ∧ S.δ d g ∈ R ∧ q g ∈ R ∧ 0 ≤ w875373 (S.w d g)
def w910758 (q : F → F) (w982453 : Set F) (d : S.Dir) : Prop :=
  ∃ v : Valuation F Γ, w877358 K v ∧ (∃ t, w875373 (v t) = 1) ∧
    (∀ g, D g ≠ 0 → (0 ≤ w875373 (v g) → 0 ≤ w875373 (v (D g))) ∧ -1 ≤ w875373 (v (D g)) - w875373 (v g)) ∧
    (∀ g, v (S.δ d g) ≤ v g ∧ v (q g) ≤ v g ^ 2) ∧
    ∀ g ∈ w982453, w875373 (S.w d g) = w875373 (v g) ∧ (S.w d g ≤ 1 → v g ≤ 1)

variable (D) in
structure w280684 (base : Set F) (T : (F → F) → (F → F) → Set F) where
  V : Type
  finite : Finite V
  root : V
  S : V → v895175 2 K F D
  q : ∀ x, (S x).Dir → F → F
  frob : ∀ x d, w702175 ((S x).w d) ((S x).δ d) (q x d)
  Edge : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  symm : ∀ e e', Edge e e' → Edge e' e
  kinds : ∀ x d, (∃ e', Edge ⟨x, d⟩ e') ∨ w464291 (S x) (q x d) base d ∨
    w910758 (S x) (q x d) (T ((S x).δ d) (q x d)) d
  edge : ∀ e e', Edge e e' → (S e.1).δ e.2 = (S e'.1).δ e'.2 ∧ q e.1 e.2 = q e'.1 e'.2 ∧ ∃ len : ℝ, 0 < len ∧
    ∀ g ∈ T ((S e.1).δ e.2) (q e.1 e.2), w875373 ((S e'.1).w e'.2 g) = -w875373 ((S e.1).w e.2 g) ∧
      w553964 ((S e'.1).w e'.2 g) = w553964 ((S e.1).w e.2 g) - len * w875373 ((S e.1).w e.2 g) ∧
      ((S e.1).w e.2 g ≤ 1 ↔ (S e'.1).w e'.2 g ≤ 1)
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Edge ⟨y, d⟩ ⟨z, d'⟩) root x
  w336717 : ∀ x, Set (S x).Dir
  height : V → ℕ
  w928708 : ∀ x, w505239 (S x) (w336717 x)
  side : ∀ e e', Edge e e' → e.2 ∈ w336717 e.1 ∨ (w336717 e'.1 = {e'.2} ∧ height e'.1 < height e.1)
  full : ∀ g ∈ base, ∀ h ∈ base, D (g / h) ≠ 0 → ∃ x d, (S x).w d g < (S x).w d h
  marks : ∀ v, w877358 K v → (∃ g ∈ base, w875373 (v g) ≠ 0) →
    ∃ x d, w494574 2 K (T ((S x).δ d) (q x d)) ((S x).w d) ((S x).δ d) v

variable (D) in
def w493529 : Prop := ∀ (base : Set F) (T : (F → F) → (F → F) → Set F), base.Finite → (∀ δ q, (T δ q).Finite) →
  Nonempty (w280684 D base T)

def w656702 : Prop := v113175 fun p _ _ _ _ D => p = 2 → v078632 D ∧ w493529 D

end w439130.w559789
