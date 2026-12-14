import Mathlib
import P.M64212

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w810138.w468798

private lemma w249082 {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    M * fromRows (0 : Matrix n n ℂ) (1 : Matrix n n ℂ) = fromRows M.toBlocks₁₂ M.toBlocks₂₂ := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  rw [fromBlocks_mul_fromRows]
  simp

private lemma w361004 {g : ℕ} {d : Type} [Fintype d] {σ : (d → ℂ) → w541248 g} {w z : d → ℂ}
    (hσ : AnalyticAt ℂ σ w) (hz : fderiv ℂ σ w z = 0) :
    w069117 ℂ (fun y => sym (σ y)) w z = 0 := by
  have hcomp : ∀ p : w612121 g, fderiv ℂ (fun y => σ y p) w z = 0 := by
    intro p
    have hp := (hasFDerivAt_pi'.1 hσ.differentiableAt.hasFDerivAt) p
    rw [hp.fderiv]
    simp [hz]
  ext i j
  by_cases h : i ≤ j
  · simpa [w069117, sym, h] using hcomp ⟨(i, j), h⟩
  · simpa [w069117, sym, h] using hcomp ⟨(j, i), le_of_not_ge h⟩

theorem w752563 : w759328 := by
  intro hU g d _ w656176 σ w z hgm hσ hB w557112 hz
  set G := w656176 w with hG
  set S := sym (σ w) with hS
  set w327731 := w069117 ℂ w656176 w z with w382075
  have hB0 : G.toBlocks₁₂ = S * G.toBlocks₂₂ := hB.self_of_nhds
  have w757395 : w906474 ℂ (fun y => sym (σ y)) {w} := by
    intro i j x hx
    rw [Set.mem_singleton_iff.1 hx]
    have hp : ∀ p : w612121 g, AnalyticAt ℂ (fun y => σ y p) w := analyticAt_pi_iff.1 hσ
    by_cases h : i ≤ j
    · simpa [sym, h] using hp ⟨(i, j), h⟩
    · simpa [sym, h] using hp ⟨(j, i), le_of_not_ge h⟩
  have w695226 : w906474 ℂ (fun y => (w656176 y).toBlocks₂₂) {w} := fun i j => hgm (Sum.inr i) (Sum.inr j)
  have w728137 := ((hU ℂ (d → ℂ) {w}).1 (Fin g) (Fin g) (Fin g) _ _ w757395 w695226).2 w rfl z
  have w600512 : w327731.toBlocks₁₂ = S * w327731.toBlocks₂₂ := by
    have w963259 : w069117 ℂ (fun y => (w656176 y).toBlocks₁₂) w z =
        w069117 ℂ (fun y => sym (σ y) * (w656176 y).toBlocks₂₂) w z := by
      ext i j
      simp only [w069117, of_apply]
      rw [Filter.EventuallyEq.fderiv_eq (hB.mono fun y hy => congrFun (congrFun hy i) j)]
    rw [w728137, w361004 hσ hz, Matrix.zero_mul, zero_add] at w963259
    have h12 : w327731.toBlocks₁₂ = w069117 ℂ (fun y => (w656176 y).toBlocks₁₂) w z := by ext i j; rfl
    have w209487 : w327731.toBlocks₂₂ = w069117 ℂ (fun y => (w656176 y).toBlocks₂₂) w z := by ext i j; rfl
    rw [h12, w209487, w963259]
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.2 w557112
  have hcol : G⁻¹ * fromRows S (1 : w300491 g) * G.toBlocks₂₂ = fromRows (0 : w300491 g) (1 : w300491 g) := by
    have w908846 : fromRows S (1 : w300491 g) * G.toBlocks₂₂ = G * fromRows (0 : w300491 g) (1 : w300491 g) := by
      rw [w249082, fromRows_mul, one_mul, hB0]
    rw [Matrix.mul_assoc, w908846, ← Matrix.mul_assoc, nonsing_inv_mul _ hunit, Matrix.one_mul]
  have hleft : (fromCols (0 : w300491 g) (1 : w300491 g) * G⁻¹ * fromRows S (1 : w300491 g)) * G.toBlocks₂₂ = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc G⁻¹, hcol, fromCols_mul_fromRows]
    simp
  have hright : G.toBlocks₂₂ * (fromCols (0 : w300491 g) (1 : w300491 g) * G⁻¹ * fromRows S (1 : w300491 g)) = 1 :=
    mul_eq_one_comm.1 hleft
  have w225853 : ev S (w327731 * G⁻¹) * G.toBlocks₂₂ = 0 := by
    simp only [ev]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc G⁻¹, hcol,
      w249082, fromCols_mul_fromRows, w600512]
    simp
  calc ev S (w327731 * G⁻¹) = ev S (w327731 * G⁻¹) * (G.toBlocks₂₂ *
        (fromCols (0 : w300491 g) (1 : w300491 g) * G⁻¹ * fromRows S (1 : w300491 g))) := by rw [hright, Matrix.mul_one]
    _ = 0 := by rw [← Matrix.mul_assoc, w225853, Matrix.zero_mul]

end w810138.w468798
