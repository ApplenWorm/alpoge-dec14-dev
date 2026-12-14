import Mathlib
import P.M28223
import P.M62824
import P.M81519
import P.M56924

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.U

open Polynomial WeierstrassCurve.Affine UpperHalfPlane ModularForm

noncomputable section

def w745393 (L : PeriodPair) (c : ℂ) : WeierstrassCurve ℂ :=
  { a₁ := 0, a₂ := c, a₃ := 0, a₄ := c ^ 2 / 3 - L.g₂ / 4,
    a₆ := c ^ 3 / 27 - L.g₂ * c / 12 - L.g₃ / 4 }

def w229205 (L : PeriodPair) (c z : ℂ) : ℂ := PeriodPair.weierstrassP L z - c / 3

def w904413 (L : PeriodPair) (z : ℂ) : ℂ := PeriodPair.derivWeierstrassP L z / 2

open scoped Classical in
def w582343 (L : PeriodPair) (c : ℂ) (W : WeierstrassCurve ℂ) (z : ℂ) : W.toAffine.Point :=
  if h : z ∉ L.lattice ∧ W.toAffine.Nonsingular (w229205 L c z) (w904413 L z) then
    .some (w229205 L c z) (w904413 L z) h.2
  else 0

def w711415 (L L' : PeriodPair) (c : ℂ) (W : WeierstrassCurve ℂ) : AddSubgroup W.toAffine.Point :=
  AddSubgroup.closure (w582343 L c W '' (L'.lattice : Set ℂ))

def w749136 : Prop := ∀ c : ℂ, ∃ τ : ℍ, E₄ τ ^ 3 = c * ModularForm.discriminant τ

def w562143 : Prop :=
  ∀ (L : PeriodPair) (τ : ℍ), L.ω₁ = 1 → L.ω₂ = (τ : ℂ) →
    L.G 4 = 2 * riemannZeta 4 * E₄ τ ∧ L.G 6 = 2 * riemannZeta 6 * E₆ τ

def w253659 : Prop :=
  ∀ (L L' : PeriodPair) (s : ℂ), s ≠ 0 → L'.ω₁ = s * L.ω₁ → L'.ω₂ = s * L.ω₂ →
    L'.g₂ = s⁻¹ ^ 4 * L.g₂ ∧ L'.g₃ = s⁻¹ ^ 6 * L.g₃

def w414772 : Prop :=
  ∀ L : PeriodPair, ∃ L' : PeriodPair, L'.lattice = L.lattice ∧ v354052 L'

def w383021 : Prop :=
  ∀ g2 w731638 : ℂ, g2 ^ 3 ≠ 27 * w731638 ^ 2 → ∃ L : PeriodPair, L.g₂ = g2 ∧ L.g₃ = w731638 ∧ v354052 L

def w075778 : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 → ∃ L : PeriodPair, v354052 L ∧ w069397 L (v150566 l) = f l

def w851666 : Prop :=
  ∀ (L : PeriodPair) (c : ℂ),
    (∀ a b : ℂ, w582343 L c (w745393 L c) (a + b) = w582343 L c (w745393 L c) a + w582343 L c (w745393 L c) b) ∧
    (∀ z : ℂ, w582343 L c (w745393 L c) z = 0 ↔ z ∈ L.lattice) ∧
    Function.Surjective (w582343 L c (w745393 L c))

def w679041 : Prop :=
  ∀ (L : PeriodPair) (a b : ℂ), a ∉ L.lattice → b ∉ L.lattice →
    PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L b →
    PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L b → a - b ∈ L.lattice

def w131264 : Prop :=
  ∀ (L : PeriodPair) (c w z : ℂ), w ∉ L.lattice →
    w582343 L c (w745393 L c) z + w582343 L c (w745393 L c) (w - z) = w582343 L c (w745393 L c) w

def w989226 : Prop :=
  ∀ (L : PeriodPair) (c a b : ℂ),
    w582343 L c (w745393 L c) (a + b) = w582343 L c (w745393 L c) a + w582343 L c (w745393 L c) b

def w036511 : Prop :=
  ∀ (L : PeriodPair) (x0 : ℂ), ∃ z : ℂ, z ∉ L.lattice ∧ PeriodPair.weierstrassP L z = x0

def w040740 : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair), w069397 L (v150566 l) = f l → L.lattice ≤ L'.lattice →
    Finite (w711415 L L' (v150566 l) (w651222 l)) ∧
      ∀ z : ℂ, z ∉ L'.lattice →
        PeriodPair.weierstrassP L' z - v150566 l / 3 =
          RatFunc.eval (RingHom.id ℂ) (w229205 L (v150566 l) z) (V.w248530 l (w711415 L L' (v150566 l) (w651222 l)))

def w947449 : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair), w069397 L (v150566 l) = f l → L.lattice ≤ L'.lattice →
    ∀ z : ℂ, z ∉ L'.lattice →
      w904413 L' z = w904413 L z *
        RatFunc.eval (RingHom.id ℂ) (w229205 L (v150566 l) z) (w053562 (V.w248530 l (w711415 L L' (v150566 l) (w651222 l))))

def w548189 : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair), w069397 L (v150566 l) = f l → L.lattice ≤ L'.lattice →
    w069397 L' (v150566 l) = g l (w711415 L L' (v150566 l) (w651222 l))

def w784776 : Prop :=
  ∀ (l : ℂ) (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ), w069397 L (v150566 l) = f l →
    L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂ →
    L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂ →
      v121985 l (w711415 L L' (v150566 l) (w651222 l)) = M.det.natAbs

def w223738 : Prop :=
  ∀ (L L' : PeriodPair) (M : Matrix (Fin 2) (Fin 2) ℤ),
    L.ω₁ = (M 0 0 : ℂ) * L'.ω₁ + (M 0 1 : ℂ) * L'.ω₂ →
    L.ω₂ = (M 1 0 : ℂ) * L'.ω₁ + (M 1 1 : ℂ) * L'.ω₂ →
    (∃ w ∈ L'.lattice, ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ L.lattice → M.det.natAbs ≤ k) →
      ∀ k : ℕ, (∀ i j, (k : ℤ) ∣ M i j) → k = 1

def w732818 : Prop := w040740 ∧ w947449 ∧ w548189 ∧ w784776 ∧ w223738

def w464547 : Prop :=
  ∀ (L : PeriodPair) (β : ℂ), (∀ z ∈ L.lattice, β * z ∈ L.lattice) → IsIntegral ℤ β

def w773039 : Prop :=
  ∀ (l : ℂ) (L : PeriodPair), w069397 L (v150566 l) = f l → ∀ β : ℂ, β ≠ 0 →
    (∀ z ∈ L.lattice, β * z ∈ L.lattice) →
    ∃ φ : (w651222 l).toAffine.Point →+ (w651222 l).toAffine.Point,
      (∀ z : ℂ, φ (w582343 L (v150566 l) (w651222 l) z) = w582343 L (v150566 l) (w651222 l) (β * z)) ∧
      ∃ a b : ℂ[X], b ≠ 0 ∧
        ∀ (x y : ℂ) (h : (w651222 l).toAffine.Nonsingular x y), b.eval x ≠ 0 →
          ∃ (y' : ℂ) (h' : (w651222 l).toAffine.Nonsingular (a.eval x / b.eval x) y'),
            φ (.some x y h) = .some (a.eval x / b.eval x) y' h'

def w914023 : Prop :=
  ∀ (l : ℂ), IsAlgebraic ℚ l → ∀ (x y : ℂ) (h : (w651222 l).toAffine.Nonsingular x y),
    addOrderOf (Point.some x y h : (w651222 l).toAffine.Point) ≠ 0 →
      IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y

def w284696 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (l : AlgebraicClosure K), w825720 W l →
    ∀ (ι : AlgebraicClosure K →+* ℂ) (L : PeriodPair), w069397 L (v150566 (ι l)) = f (ι l) →
    ∀ β : ℂ, (∀ z ∈ L.lattice, β * z ∈ L.lattice) → (∀ n : ℤ, β ≠ n) → w203433 W

theorem w777413 (L : PeriodPair) (l : ℂ) (h : w069397 L (v150566 l) = f l) :
    w745393 L (v150566 l) = w651222 l := by
  have h0 := congrArg (Polynomial.eval 0) h
  have h1 := congrArg (Polynomial.eval 1) h
  have hm := congrArg (Polynomial.eval (-1)) h
  simp only [w069397, f, v150566, eval_sub, eval_mul, eval_pow, eval_add, eval_X, eval_C, eval_one] at h0 h1 hm
  simp only [w745393, w651222, v150566, WeierstrassCurve.mk.injEq, true_and]
  refine ⟨?_, ?_⟩
  · linear_combination (h1 - hm) / 2
  · linear_combination h0

end

end w733392.w556726.U
