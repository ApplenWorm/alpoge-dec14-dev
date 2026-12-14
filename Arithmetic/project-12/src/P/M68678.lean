import P.M85346

noncomputable section
namespace w439130.w057554
open w439130.w469703

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : v420879 l D)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

def v420879.w514595 : Prop := ∀ i, ∃ η Φ, v961944 (A.z i) (A.c i) η Φ ∧ (A.H i).tov930451.w077896 η ∧ w440473 (A.z i) (A.c i) η
def v420879.v977017 (s : A.I × K) (w : Valuation F Γ) : Prop := (w231743 (A.c s.1) s.2 ∨ s.2 = 0) ∧
  Odd (w875373 (w (A.z s.1 - ι s.2))) ∧
  ∀ g h, (∀ ρ, w668408 (A.c s.1) s.2 ρ → (A.H s.1).v s.2 ρ g ≤ (A.H s.1).v s.2 ρ h) → w g ≤ w h
def v420879.drop (s : A.I × K) (w : Valuation F Γ) : ℤ := w875373 (w (A.z s.1 - ι s.2)) - w875373 (w (D (A.z s.1)))
def v420879.w682111 (base : Set F) (s : A.I × K) (w : Valuation F Γ) : Prop := ∃ P : Set K,
  (∀ b ∈ P, w231743 (A.c s.1) b ∧ ∀ g ∈ base, w875373 ((A.H s.1).u b g) = 0) ∧
  ∀ g, (∀ b ∈ P, (A.H s.1).u b g ≤ 1) → 0 ≤ w875373 (w g)
def v420879.w222322 (T : Set F) (s : A.I × K) (w : Valuation F Γ) : Prop := w231743 (A.c s.1) s.2 ∧ ∀ g ∈ T,
  w875373 (w g) = w875373 ((A.H s.1).u s.2 g) ∧ (w g ≤ 1 → (A.H s.1).u s.2 g ≤ 1) ∧
  ∀ t : K, t ≠ 0 → (A.H s.1).u s.2 (g - ι t) < 1 → w g = w (ι t)

structure v394223 (base : Set F) (T : A.I × K → Set F) where
  V : Type
  finite : Finite V
  root : V
  S : V → v895175 p K F D
  src : (Σ x, (S x).Dir) → A.I × K
  w617739 : ∀ e, A.v977017 (src e) ((S e.1).w e.2) ∧ (S e.1).δ e.2 = (A.H (src e).1).δ (src e).2 ∧
    A.drop (src e) ((S e.1).w e.2) ≤ 1
  Edge : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  symm : ∀ e e', Edge e e' → Edge e' e
  kinds : ∀ e, (∃ e', Edge e e') ∨ A.w682111 base (src e) ((S e.1).w e.2) ∨
    A.w222322 (T (src e)) (src e) ((S e.1).w e.2)
  edge : ∀ e e', Edge e e' → src e = src e' ∧ ∃ len : ℝ, 0 < len ∧
    ∀ g ∈ T (src e), w875373 ((S e'.1).w e'.2 g) = -w875373 ((S e.1).w e.2 g) ∧
      w553964 ((S e'.1).w e'.2 g) = w553964 ((S e.1).w e.2 g) - len * w875373 ((S e.1).w e.2 g) ∧
      ((S e.1).w e.2 g ≤ 1 ↔ (S e'.1).w e'.2 g ≤ 1)
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Edge ⟨y, d⟩ ⟨z, d'⟩) root x
  core : V → Prop
  up : ∀ x, (S x).Dir
  w694462 : ∀ x, Bool → (S x).Dir
  height : V → ℕ
  side : ∀ e e', Edge e e' → (¬ core e'.1 ∧ e'.2 = up e'.1 ∧ height e'.1 < height e.1) ∨
    (¬ core e.1 ∧ e.2 = up e.1) ∨ (core e.1 ∧ core e'.1 ∧ v949032 (S e.1) e.2 ∧
      A.drop (src e) ((S e.1).w e.2) ≤ 0 ∧ ∃ b, e.2 = w694462 e.1 b)
  w476332 : ∀ x, ¬ core x → A.drop (src ⟨x, up x⟩) ((S x).w (up x)) ≤ 0
  full : ∀ g ∈ base, ∀ h ∈ base, D (g / h) ≠ 0 → ∃ x d, (S x).w d g < (S x).w d h
  marks : ∀ i a, w231743 (A.c i) a → (∃ g ∈ base, w875373 ((A.H i).u a g) ≠ 0) →
    ∃ e, src e = (i, a) ∧ A.w222322 (T (i, a)) (i, a) ((S e.1).w e.2)
end

def w790453 : Prop := Over fun _ _ _ _ _ D => ∀ l (A : v420879 l D), v078632 D → ∀ base T, base.Finite →
  (∀ s, (T s).Finite) → Nonempty (v394223 A base T)
def w807461 : Prop := Over fun p _ _ _ _ D => ∀ l α x y, w396384 p l → w624042 D α x y → ‖α‖ ≤ 1 →
  ‖α ^ 3 - 27‖ = 1 → ∃ A : v420879 l D, A.w514595
def w786986 : Prop := Over fun p _ _ _ _ D => ∀ l α x y, w396384 p l → w624042 D α x y → 1 < ‖α‖ →
  ∃ A : v420879 l D, A.w514595
def w021834 : Prop := w874488 → w265654 → v903803 → w209990 → w807461
def w721060 : Prop := w874488 → w265654 → v903803 → w209990 → w786986
def w723936 : Prop := w790453 → v288449

theorem w671643 (h : w021834) : w873087 := fun h1 h2 h3 h4 p _ F _ _ D l α x y a b c d =>
  (h h1 h2 h3 h4 p F D l α x y a b c d).nonempty

theorem w105605 (h : w721060) : w737011 := fun h1 h2 h3 h4 p _ F _ _ D l α x y a b c =>
  (h h1 h2 h3 h4 p F D l α x y a b c).nonempty

end w439130.w057554
