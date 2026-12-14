import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392

open NumberField IsDedekindDomain Height Polynomial WeierstrassCurve.Affine

noncomputable section

abbrev v818239 {F : Type*} [Field F] [CharZero F] (t : F) : ℝ := absLogHeight₁ t

def w351889 (F : Type*) [Field F] [NumberField F] (x : F) : ℝ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 F),
    if v.valuation F x ≠ 1 ∨ v.valuation F (1 - x) ≠ 1 then (Ideal.absNorm v.asIdeal : ℝ) else 1

def w475315 (F : Type*) [Field F] [NumberField F] (t : F) : ℝ :=
  Real.log (w351889 F t) / (Module.finrank ℚ F : ℝ)

def w280798 (F : Type*) [Field F] [NumberField F] : ℝ :=
  Real.log |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ)

def w386165 (A : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (t : F), t ≠ 0 → t ≠ 1 →
    v818239 t ≤ A * (Module.finrank ℚ F : ℝ) ^ B * (1 + w475315 F t + w280798 F)

noncomputable instance w647295 (K : Type) [Field K] : DecidableEq (AlgebraicClosure K) :=
  Classical.decEq _

abbrev w300491 {K : Type} [Field K] (W : WeierstrassCurve K) : Type :=
  (W.toAffine⁄(AlgebraicClosure K)).Point

abbrev w670872 {K : Type} [Field K] (W : WeierstrassCurve K)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) : w300491 W →+ w300491 W :=
  Point.map (W' := W.toAffine) (σ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K)

def w434398 {K : Type} [Field K] (W : WeierstrassCurve K) (N : ℕ) : Prop :=
  ∃ T : w300491 W, addOrderOf T = N ∧
    ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, w670872 W σ T ∈ AddSubgroup.zmultiples T

def w203433 {K : Type} [Field K] (W : WeierstrassCurve K) : Prop :=
  ∃ φ : w300491 W →+ w300491 W, (∀ n : ℤ, ∃ P : w300491 W, φ P ≠ n • P) ∧
    ∃ a b : (AlgebraicClosure K)[X], b ≠ 0 ∧
      ∀ (x y : AlgebraicClosure K) (h : (W.toAffine⁄(AlgebraicClosure K)).Nonsingular x y),
        b.eval x ≠ 0 → ∃ (y' : AlgebraicClosure K)
          (h' : (W.toAffine⁄(AlgebraicClosure K)).Nonsingular (a.eval x / b.eval x) y'),
          φ (Point.some x y h) = Point.some (a.eval x / b.eval x) y' h'

def w827482 (c κ : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
    ¬ w203433 W → w434398 W N →
      (N : ℝ) ≤ c * ((Module.finrank ℚ K : ℝ) * (1 + v818239 W.j)) ^ κ

def w176945 (A : ℝ) (B : ℕ) (d : ℕ) : ℕ := ⌈1024 * A * (6 * (d : ℝ)) ^ (B + 4)⌉₊

def w456038 : ℕ := 10 ^ 53

def w361551 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → w386165 A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      w434398 W N →
        N ≤ w176945 A B (Module.finrank ℚ K) ^ w456038 ∨
          v818239 W.j ≤ (w176945 A B (Module.finrank ℚ K) : ℝ) ^ w456038 * Real.log (6 * N)

def w852176 : Prop :=
  ∀ (A : ℝ) (B : ℕ) (c κ : ℝ), 1 ≤ A → w386165 A B → 1 ≤ c → 1 ≤ κ → w827482 c κ →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      ¬ w203433 W → w434398 W N →
        (N : ℝ) ≤ 6 * c ^ 2 * (2 * κ * (w176945 A B (Module.finrank ℚ K) : ℝ) ^ (w456038 + 2)) ^ (2 * κ)

theorem w156550 {K : Type} [Field K] (W : WeierstrassCurve K) : w434398 W 1 :=
  ⟨0, addOrderOf_zero, fun σ => by simp⟩

theorem w936218 {A : ℝ} (hA : 1 ≤ A) (B : ℕ) {d : ℕ} (hd : 1 ≤ d) : 1024 ≤ w176945 A B d := by
  unfold w176945
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have w911673 : (1 : ℝ) ≤ 6 * (d : ℝ) := by linarith
  have h1 : (1 : ℝ) ≤ (6 * (d : ℝ)) ^ (B + 4) := one_le_pow₀ w911673
  have h2 : (1024 : ℝ) ≤ 1024 * A * (6 * (d : ℝ)) ^ (B + 4) := by nlinarith
  have h3 : ((1024 : ℕ) : ℝ) ≤ (⌈1024 * A * (6 * (d : ℝ)) ^ (B + 4)⌉₊ : ℝ) :=
    le_trans (by norm_num) (le_trans h2 (Nat.le_ceil _))
  exact_mod_cast h3

end

end w733392
