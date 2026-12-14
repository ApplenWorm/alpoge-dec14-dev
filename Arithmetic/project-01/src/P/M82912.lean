import P.M83720
import P.M58505
import P.M50399

namespace w595962

open w242173.K w123946 Matrix w807688 NumberField

section
variable {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (w811617 (Fin g)))

def w463289 (q : ℕ) (F : V (Fin g) → ℂ) : Prop := w750543 Ω q F ∧ ∀ l ∈ L, v159054 q (v382633 l) F = F

noncomputable def v412643 (r : ℕ) (t : w811617 (Fin g)) (a : V (Fin g)) : ℂ := v159054 1 (v382633 t) (w385834 Ω) ((r : ℝ) • a)

variable {L}

def w492574 (u : AddMonoid.End (w811617 (Fin g) ⧸ L)) (n : ℕ) (a a' : w811617 (Fin g)) : Prop :=
  u ((n : ℚ)⁻¹ • a : w811617 (Fin g)) = ((n : ℚ)⁻¹ • a' : w811617 (Fin g))

def w276763 (σ : RingAut ℂ) (u : AddMonoid.End (w811617 (Fin g) ⧸ L)) (F F' : V (Fin g) → ℂ) : Prop :=
  ∀ a, ∃ n ≠ 0, ∀ a', w492574 u n a a' → σ (F (v382633 a)) = F' (v382633 a')

end

structure w544855 (g k : ℕ) (Γ : Subgroup (RingAut ℂ)) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  lattice : AddSubgroup (w811617 (Fin g))
  action : Γ →* AddMonoid.End (w811617 (Fin g) ⧸ lattice)
  w499241 : w421579 Ω
  ne_zero : k ≠ 0
  le : lattice ≤ w829584 _
  exponent : ∀ l ∈ w829584 _, k • l ∈ lattice
  pairing : ∀ (σ : Γ) a b, ∃ n ≠ 0, ∀ a' b', w492574 (action σ) n a a' → w492574 (action σ) n b b' →
    σ.1 (ex (w419095 a b : ℚ)) = ex (w419095 a' b' : ℚ)
  conjugate : ∀ σ : Γ, ∃ r ≠ 0, ∃ F ≠ 0, ∃ F', w463289 Ω lattice (r ^ 2) F ∧ w463289 Ω lattice (r ^ 2) F' ∧
    w276763 σ.1 (action σ) F F'

namespace w544855
variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : w544855 g k Γ)

def v144756 : Set (w811617 (Fin g) ⧸ X.lattice) := {y | ∀ σ, X.action σ y = y}

def w948751 (r : ℕ) : Prop := ∀ F, w463289 X.Ω X.lattice (r ^ 2) F →
  (∀ a : w811617 (Fin g), (a : w811617 (Fin g) ⧸ X.lattice) ∈ X.v144756 → F (v382633 a) = 0) → F = 0

structure w826904 (p : w811617 (Fin g) →ₗ[ℚ] w811617 (Fin g)) (c : ℕ) : Prop where
  linear : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a, w443008 X.Ω (v382633 (p a)) = N *ᵥ w443008 X.Ω (v382633 a)
  adjoint : ∀ a b, w419095 (p a) b = w419095 a (p b)
  idempotent : ∀ a, p (p a) = p a
  proper : p ≠ LinearMap.id
  denominator : ∀ l ∈ X.lattice, c • p l ∈ X.lattice
  w050415 : ∀ σ a, ∃ a', X.action σ (p a) = p a'

end w544855

def w941755 : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ (t : ℕ) (K : w870640) [NumberField K] (A : w589644 K),
  dim A + Module.finrank ℚ K ≤ t → ∃ (Γ : _) (X : w544855 (8 * dim A) 1 Γ), Γ.index ≠ 0 ∧ Γ.index ≤ D t ∧
    {P : w207321 A | IsOfFinAddOrder P ∧ ∀ s : v419327 K, s • P = P}.encard ≤ X.v144756.encard

def w482153 : Prop := ∀ g Γ (X : w544855 g 1 Γ), Γ.index ≠ 0 →
  ∃ Y : w544855 (g * Γ.index) 1 ⊤, X.v144756.encard ≤ Y.v144756.encard

def w470843 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ g k r t Γ (X : w544855 g k Γ), g + k + r ≤ t → r ≠ 0 →
  Even r → ¬ X.w948751 r → ∃ p, X.w826904 p (H t).factorial ∧
    ∀ y ∈ X.v144756, ∃ a, (H t).factorial • y = (p a : w811617 (Fin g))

def w436017 : Prop := ∀ g k c Γ (X : w544855 g k Γ) p, c ≠ 0 → X.w826904 p c →
  ∃ g' < g, ∃ Y : w544855 g' (k * k * c) Γ,
    {y ∈ X.v144756 | ∃ a, y = (p a : w811617 (Fin g))}.encard ≤ Y.v144756.encard

def w778614 : Prop := ∀ e C, w313156.w299671 e C → ∃ r B : ℕ → ℕ,
  (Computable e → Computable₂ C → Computable r ∧ Computable B) ∧ ∀ t, r t ≠ 0 ∧ Even (r t) ∧
    ∀ g k (X : w544855 g k ⊤), g + k ≤ t → X.w948751 (r t) → X.v144756.encard ≤ B t

end w595962
