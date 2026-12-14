module

public import P.M65369
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.StdBasis

@[expose] public section

open Finset

private lemma w971673 {F : Type*} [Field F]
    (f : Matrix (Fin 2) (Fin 2) F →ₗ[F] F) (M : Matrix (Fin 2) (Fin 2) F) :
    f M = f (Matrix.single 0 0 1) * M 0 0 + f (Matrix.single 0 1 1) * M 0 1 +
      f (Matrix.single 1 0 1) * M 1 0 + f (Matrix.single 1 1 1) * M 1 1 := by
  have h : ∀ i j, f (Matrix.single i j (M i j)) = f (Matrix.single i j 1) * M i j := by
    intro i j
    rw [show Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : F) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [Fin.sum_univ_two, map_add, h]
  ring

theorem Matrix.SpecialLinearGroup.w372919 {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (f : Matrix (Fin 2) (Fin 2) F →ₗ[F] F) (hf : f ≠ 0) (t : F) :
    #{g : Matrix.SpecialLinearGroup (Fin 2) F | f (g : Matrix (Fin 2) (Fin 2) F) = t} ≤
      2 * Fintype.card F ^ 2 := by
  set α := f (Matrix.single 0 0 1)
  set β := f (Matrix.single 0 1 1)
  set γ := f (Matrix.single 1 0 1)
  set δ := f (Matrix.single 1 1 1)
  have key : ∀ M, f M = α * M 0 0 + β * M 0 1 + γ * M 1 0 + δ * M 1 1 :=
    w971673 f
  have w713276 : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 ∨ δ ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact hf (LinearMap.ext fun M ↦ by rw [key, h1, h2, h3, h4]; simp)
  refine le_trans ?_ (w823525 α β γ δ 1 t w713276)
  refine card_le_card_of_injOn
    (fun g : Matrix.SpecialLinearGroup (Fin 2) F ↦
      ((g : Matrix (Fin 2) (Fin 2) F) 0 0, (g : Matrix (Fin 2) (Fin 2) F) 0 1,
        (g : Matrix (Fin 2) (Fin 2) F) 1 0, (g : Matrix (Fin 2) (Fin 2) F) 1 1)) ?_ ?_
  · intro g hg
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
    refine ⟨?_, by rw [← key]; exact hg⟩
    rw [← Matrix.det_fin_two]
    exact g.det_coe
  · intro g _ g' _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    ext i j
    fin_cases i <;> fin_cases j <;> assumption
