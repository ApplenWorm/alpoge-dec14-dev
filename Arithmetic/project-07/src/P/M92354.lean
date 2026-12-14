module

public import Mathlib

@[expose] public section

namespace w387988

open Matrix

variable {p : ℕ} [Fact p.Prime]

theorem w433345 {G : Subgroup (GL (Fin 2) (ZMod p))}
    (w573381 : ∃ v : Fin 2 → ZMod p, v ≠ 0 ∧
      ∀ h ∈ G, ∃ c : ZMod p, (h : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v = c • v) :
    ∃ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ ≠ 0 ∧ ψ.trace = 0 ∧
      ∀ g ∈ G, ∃ c : ZMod p, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * ψ = c • (ψ * g) := by
  obtain ⟨v, w961853, w111912⟩ := w573381
  refine ⟨!![-(v 0 * v 1), v 0 * v 0; -(v 1 * v 1), v 1 * v 0], ?_, ?_, ?_⟩
  · intro h
    apply w961853
    have h0 : v 0 * v 0 = 0 := by simpa using congrFun (congrFun h 0) 1
    have h1 : v 1 * v 1 = 0 := by simpa using congrFun (congrFun h 1) 0
    ext i
    fin_cases i <;> simp_all
  · simp [Matrix.trace_fin_two, mul_comm]
  · intro g hg
    obtain ⟨c, hc⟩ := w111912 g hg
    have hd := Matrix.GeneralLinearGroup.det_ne_zero g
    set M : Matrix (Fin 2) (Fin 2) (ZMod p) := (g : Matrix (Fin 2) (Fin 2) (ZMod p))
    set ψ : Matrix (Fin 2) (Fin 2) (ZMod p) :=
      !![-(v 0 * v 1), v 0 * v 0; -(v 1 * v 1), v 1 * v 0] with hψ
    have w926895 : M 0 0 * v 0 + M 0 1 * v 1 = c * v 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 0
    have E2 : M 1 0 * v 0 + M 1 1 * v 1 = c * v 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 1
    rw [Matrix.det_fin_two] at hd
    have w618186 : M * ψ = c • ψ := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hψ, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two]
      · linear_combination (-v 1) * w926895
      · linear_combination v 0 * w926895
      · linear_combination (-v 1) * E2
      · linear_combination v 0 * E2
    have w529297 : c • (ψ * M) = (M 0 0 * M 1 1 - M 0 1 * M 1 0) • ψ := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hψ, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      · linear_combination v 0 * (-M 1 0 * w926895 + M 0 0 * E2)
      · linear_combination v 0 * (-M 1 1 * w926895 + M 0 1 * E2)
      · linear_combination v 1 * (-M 1 0 * w926895 + M 0 0 * E2)
      · linear_combination v 1 * (-M 1 1 * w926895 + M 0 1 * E2)
    refine ⟨c ^ 2 * (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹, ?_⟩
    rw [w618186, mul_comm, ← smul_smul, pow_two, ← smul_smul, w529297, smul_smul, smul_smul,
      mul_right_comm, inv_mul_cancel₀ hd, one_mul]

end w387988
