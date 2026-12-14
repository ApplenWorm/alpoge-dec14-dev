import Mathlib
import P.M52385
import P.M19542

noncomputable section
namespace w810138.w881643
open Matrix Complex
variable {g : ℕ}

theorem w128584 (A B : v460876 g ℝ) : toC (A * B) = toC A * toC B := by
  simp only [toC]; exact Matrix.map_mul (f := Complex.ofRealHom)

theorem w081185 (A B : v460876 g ℝ) : toC (A + B) = toC A + toC B := by
  ext i j; simp [toC]

theorem w945738 (A B : v460876 g ℝ) : toC (A - B) = toC A - toC B := by
  ext i j; simp [toC]

theorem w220188 : toC (1 : v460876 g ℝ) = 1 := by
  ext i j; simp [toC, one_apply]; split_ifs <;> simp

theorem w761170 (A : v460876 g ℝ) : toC Aᵀ = (toC A)ᵀ := by
  ext i j; simp [toC]

theorem w162052 : toC (J (Fin g) ℝ) = J (Fin g) ℂ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;>
    simp [toC, Matrix.J, one_apply] <;> split_ifs <;> simp

theorem w490281 : Function.Injective (toC : v460876 g ℝ → v460876 g ℂ) :=
  Matrix.map_injective Complex.ofReal_injective

theorem w273380 (A : v460876 g ℝ) : (toC A).map (starRingEnd ℂ) = toC A := by
  ext i j; simp [toC]

theorem w534740 (τ : w300491 g) : w199037 (w199037 τ) = τ := by
  ext i j; simp [w199037]

theorem w444519 (τ : w300491 g) : (w073643 τ).map (starRingEnd ℂ) = w073643 (w199037 τ) := by
  ext i j; rcases i with i | i <;> simp [w073643, w199037]
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem w993256 (τ : w300491 g) : (w805591 τ).map (starRingEnd ℂ) = w805591 (w199037 τ) := by
  ext i j; rcases j with j | j <;> simp [w805591, w199037]
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem w399365 (τ : w300491 g) : w805591 τ * w073643 τ = 0 := by
  simp [w805591, w073643, fromCols_mul_fromRows]

theorem w389883 (τ : w300491 g) : w805591 (w199037 τ) * w073643 τ = (2 * I) • (τ.map im).map ofReal := by
  simp only [w805591, w073643, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one]
  ext i j; simp [w199037, Complex.ext_iff]; ring

theorem w592998 (τ : w300491 g) : w805591 τ * w073643 (w199037 τ) = -((2 * I) • (τ.map im).map ofReal) := by
  simp only [w805591, w073643, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one]
  ext i j; simp [w199037, Complex.ext_iff]; ring

private theorem w831985 {κ : Type} [Fintype κ] (A : v460876 g ℝ) (M : Matrix (w613553 g) κ ℂ) :
    (toC A * M).map (starRingEnd ℂ) = toC A * M.map (starRingEnd ℂ) := by
  rw [Matrix.map_mul, w273380]

private theorem w785647 {κ ι : Type} (c : ℂ) (M : Matrix κ ι ℂ) :
    (c • M).map (starRingEnd ℂ) = (starRingEnd ℂ c) • M.map (starRingEnd ℂ) := by
  ext i j; simp

private theorem w102262 {τ : w300491 g} (h : τ ∈ w499241 g) :
    ((τ.map im)⁻¹).map ofReal * (τ.map im).map ofReal = 1 := by
  have hu : IsUnit (τ.map im).det := h.2.det_pos.ne'.isUnit
  calc _ = ((τ.map im)⁻¹ * τ.map im).map ofReal := (Matrix.map_mul (f := Complex.ofRealHom)).symm
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hu]; exact Matrix.map_one _ (by simp) (by simp)

private theorem w666893 {τ : w300491 g} (h : τ ∈ w499241 g) :
    (τ.map im).map ofReal * ((τ.map im)⁻¹).map ofReal = 1 := by
  have hu : IsUnit (τ.map im).det := h.2.det_pos.ne'.isUnit
  calc _ = (τ.map im * (τ.map im)⁻¹).map ofReal := (Matrix.map_mul (f := Complex.ofRealHom)).symm
    _ = 1 := by rw [Matrix.mul_nonsing_inv _ hu]; exact Matrix.map_one _ (by simp) (by simp)

private theorem w869470 (τ : w300491 g) : w199037 τ = τ - (2 * I) • (τ.map im).map ofReal := by
  ext i j; simp [w199037, Complex.ext_iff]; ring

theorem split {τ : w300491 g} (h : τ ∈ w499241 g) :
    w073643 τ * ((τ.map im)⁻¹).map ofReal * w805591 (w199037 τ) -
      w073643 (w199037 τ) * ((τ.map im)⁻¹).map ofReal * w805591 τ = (2 * I) • 1 := by
  have hWY := w102262 h
  have hYW := w666893 h
  have w299453 : ∀ M : w300491 g, (τ.map im).map ofReal * (((τ.map im)⁻¹).map ofReal * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hYW, Matrix.one_mul]
  simp only [w073643, w805591, Matrix.mul_assoc, Matrix.mul_fromCols, fromRows_mul, Matrix.one_mul,
    Matrix.mul_one, fromCols_fromRows_eq_fromBlocks]
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, sub_eq_add_neg, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_add, Matrix.fromBlocks_inj]
  rw [w869470 τ]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc, hWY, hYW, w299453, Matrix.mul_one, smul_zero] <;> abel

theorem w450311 {τ : w300491 g} (h : τ ∈ w499241 g) : toC (w040329 τ) * w073643 τ = I • w073643 τ :=
  (((w550940 g).1 τ h).2.2.2.2 (w040329 τ)).2 rfl

theorem w827598 {τ : w300491 g} (h : τ ∈ w499241 g) : toC (w040329 τ) * w073643 (w199037 τ) = (-I) • w073643 (w199037 τ) := by
  have e := congrArg (Matrix.map · (starRingEnd ℂ)) (w450311 h)
  simp only [w831985, w785647, w444519, Complex.conj_I] at e
  exact e

theorem w186695 {τ : w300491 g} (h : τ ∈ w499241 g) : w805591 (w199037 τ) * toC (w040329 τ) = I • w805591 (w199037 τ) := by
  have key : (2 * I) • (w805591 (w199037 τ) * toC (w040329 τ)) = (2 * I) • (I • w805591 (w199037 τ)) := by
    rw [← Matrix.mul_one (w805591 (w199037 τ) * toC (w040329 τ)), ← Matrix.mul_smul, ← split h]
    have e1 : w805591 (w199037 τ) * toC (w040329 τ) * (w073643 τ * ((τ.map im)⁻¹).map ofReal * w805591 (w199037 τ)) =
        I • ((2 * I) • w805591 (w199037 τ)) := by
      rw [show w805591 (w199037 τ) * toC (w040329 τ) * (w073643 τ * ((τ.map im)⁻¹).map ofReal * w805591 (w199037 τ)) =
        w805591 (w199037 τ) * (toC (w040329 τ) * w073643 τ) * ((τ.map im)⁻¹).map ofReal * w805591 (w199037 τ) by
          simp only [Matrix.mul_assoc]]
      rw [w450311 h, Matrix.mul_smul, w389883, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.smul_mul, w666893 h]; simp
    have e2 : w805591 (w199037 τ) * toC (w040329 τ) * (w073643 (w199037 τ) * ((τ.map im)⁻¹).map ofReal * w805591 τ) = 0 := by
      rw [show w805591 (w199037 τ) * toC (w040329 τ) * (w073643 (w199037 τ) * ((τ.map im)⁻¹).map ofReal * w805591 τ) =
        w805591 (w199037 τ) * (toC (w040329 τ) * w073643 (w199037 τ)) * ((τ.map im)⁻¹).map ofReal * w805591 τ by
          simp only [Matrix.mul_assoc]]
      rw [w827598 h, Matrix.mul_smul, w399365]; simp
    rw [Matrix.mul_sub, e1, e2, sub_zero, smul_comm]
  exact smul_right_injective _ (by simp) key

theorem w881317 {τ : w300491 g} (h : τ ∈ w499241 g) : w805591 τ * toC (w040329 τ) = (-I) • w805591 τ := by
  have e := congrArg (Matrix.map · (starRingEnd ℂ)) (w186695 h)
  simp only [Matrix.map_mul, w273380, w785647, w993256, w534740,
    Complex.conj_I] at e
  exact e

theorem w398535 {τ : w300491 g} (h : τ ∈ w499241 g) {A B : v460876 g ℝ}
    (hAB : toC A * w073643 τ = toC B * w073643 τ) : A = B := by
  have hc : toC A * w073643 (w199037 τ) = toC B * w073643 (w199037 τ) := by
    have e := congrArg (Matrix.map · (starRingEnd ℂ)) hAB
    simp only [w831985, w444519] at e
    exact e
  apply w490281
  have key : (2 * I) • toC A = (2 * I) • toC B := by
    rw [← Matrix.mul_one (toC A), ← Matrix.mul_one (toC B), ← Matrix.mul_smul, ← Matrix.mul_smul,
      ← split h]
    simp only [Matrix.mul_sub, ← Matrix.mul_assoc, hAB, hc]
  exact smul_right_injective _ (by simp) key

theorem w482151 (τ s : w300491 g) : toC (w237774 τ s) = w596062 τ s + (w596062 τ s).map (starRingEnd ℂ) := by
  ext i j; simp [toC, w237774, Complex.add_conj]

theorem w037308 (τ s : w300491 g) :
    (w596062 τ s).map (starRingEnd ℂ) = w073643 τ * s.map (starRingEnd ℂ) * w805591 τ := by
  simp only [w596062, Matrix.map_mul, w444519, w993256, w534740]

theorem w599500 (τ s : w300491 g) : w805591 τ * toC (w237774 τ s) * w073643 τ =
    (4 : ℂ) • ((τ.map im).map ofReal * s * (τ.map im).map ofReal) := by
  rw [w482151, w037308, Matrix.mul_add, Matrix.add_mul]
  have e1 : w805591 τ * w596062 τ s * w073643 τ =
      (w805591 τ * w073643 (w199037 τ)) * s * (w805591 (w199037 τ) * w073643 τ) := by simp only [w596062, Matrix.mul_assoc]
  have e2 : w805591 τ * (w073643 τ * s.map (starRingEnd ℂ) * w805591 τ) * w073643 τ =
      (w805591 τ * w073643 τ) * s.map (starRingEnd ℂ) * (w805591 τ * w073643 τ) := by simp only [Matrix.mul_assoc]
  rw [e1, e2, w399365, w592998, w389883]
  simp only [Matrix.zero_mul, add_zero, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul]
  rw [smul_neg, smul_smul, ← neg_smul]; congr 1; linear_combination (-4 : ℂ) * Complex.I_sq

theorem w854565 {τ : w300491 g} (h : τ ∈ w499241 g) (s : w300491 g) : toC (w040329 τ) * w596062 τ s = (-I) • w596062 τ s := by
  simp only [w596062, ← Matrix.mul_assoc, w827598 h, Matrix.smul_mul]

theorem w606587 {τ : w300491 g} (h : τ ∈ w499241 g) (s : w300491 g) : w596062 τ s * toC (w040329 τ) = I • w596062 τ s := by
  simp only [w596062, Matrix.mul_assoc, w186695 h, Matrix.mul_smul]

theorem w002201 (τ s t : w300491 g) : w596062 τ (s + t) = w596062 τ s + w596062 τ t := by
  simp only [w596062, Matrix.mul_add, Matrix.add_mul]

theorem w354813 (τ s : w300491 g) (c : ℂ) : w596062 τ (c • s) = c • w596062 τ s := by
  simp only [w596062, Matrix.mul_smul, Matrix.smul_mul]

end w810138.w881643
