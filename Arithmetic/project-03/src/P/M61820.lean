module
public import P.M48087
public import P.M99317
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

def w886277 (g : ℕ) (k : ℤ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  fromBlocks 1 (Matrix.single 0 0 k) 0 1

def w223074 (U : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks Uᵀ 0 0 U⁻¹

def w648755 (g : ℕ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  fromBlocks (1 - Matrix.single 0 0 1) (-Matrix.single 0 0 1) (Matrix.single 0 0 1) (1 - Matrix.single 0 0 1)


private lemma w457162 {n : ℕ} (a : ℤ) :
    (Matrix.single (0 : Fin (n + 1)) (0 : Fin (n + 1)) a).map ((↑) : ℤ → ℂ) = Matrix.single 0 0 (a : ℂ) := by
  ext i j
  simp [Matrix.single_apply]

private lemma w767294 {n : ℕ} :
    (Matrix.single (0 : Fin (n + 1)) (0 : Fin (n + 1)) (1 : ℤ)) * Matrix.single 0 0 1 = Matrix.single 0 0 1 := by
  rw [Matrix.single_mul_single_same, mul_one]

theorem w341056 (k : ℤ) : w886277 g k ∈ symplecticGroup (Fin (g + 1)) ℤ := by
  rw [w886277, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, by simp, by simp⟩

theorem w375037 (k : ℤ) (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    w412481 (w886277 g k) τ = τ + Matrix.single 0 0 (k : ℂ) := by
  simp [w412481, w834333, w886277, w457162]

private lemma w177931 {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) :
    (U⁻¹.map ((↑) : ℤ → ℂ))⁻¹ = U.map ((↑) : ℤ → ℂ) := by
  apply Matrix.inv_eq_left_inv
  have h : (U * U⁻¹).map (Int.castRingHom ℂ) = 1 := by
    rw [Matrix.mul_nonsing_inv U hU]
    simp
  rw [Matrix.map_mul] at h
  exact h

theorem w134398 {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) :
    w223074 U ∈ symplecticGroup (Fin g) ℤ := by
  rw [w223074, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, by simp, ?_⟩
  simpa using Matrix.mul_nonsing_inv U hU

theorem w591880 {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) (τ : Matrix (Fin g) (Fin g) ℂ) :
    w412481 (w223074 U) τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ) := by
  simp [w412481, w834333, w223074, w177931 hU, Matrix.transpose_map]

theorem w245621 : w648755 g ∈ symplecticGroup (Fin (g + 1)) ℤ := by
  rw [w648755, SymplecticGroup.fromBlocks_mem_iff]
  have hE := w767294 (n := g)
  refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.sub_mul, Matrix.mul_sub, hE]

private lemma w219569 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    w834333 (w648755 g) τ = of fun i j => if i = 0 then τ 0 j else (1 : Matrix _ _ ℂ) i j := by
  ext i j
  by_cases hi : i = 0
  · subst hi
    simp [w834333, w648755, w457162, Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply,
      Matrix.map_sub]
  · have hi' : ¬(0 : Fin (g + 1)) = i := fun h => hi h.symm
    simp [w834333, w648755, w457162, Matrix.mul_apply, Matrix.one_apply, hi, hi',
      Matrix.map_sub]

private lemma w068641 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (w648755 g).toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + (w648755 g).toBlocks₁₂.map ((↑) : ℤ → ℂ) =
      of fun i j => if i = 0 then (if j = 0 then -1 else 0) else τ i j := by
  ext i j
  by_cases hi : i = 0
  · subst hi
    simp [w648755, w457162, Matrix.mul_apply, Matrix.single_apply, Matrix.map_sub,
      Matrix.sub_mul, eq_comm]
    split_ifs <;> simp
  · have hi' : ¬(0 : Fin (g + 1)) = i := fun h => hi h.symm
    simp [w648755, w457162, Matrix.mul_apply, hi, hi', Matrix.map_sub, Matrix.sub_mul]

theorem w274844 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (w834333 (w648755 g) τ).det = τ 0 0 := by
  rw [w219569, Matrix.det_of_isUpperTriangular]
  · rw [Fin.prod_univ_succ]
    simp [Fin.succ_ne_zero]
  · intro i j hij
    have hi : i ≠ 0 := by
      rintro rfl
      exact absurd hij (Fin.not_lt_zero j)
    have hji : j < i := hij
    simp [hi, Matrix.one_apply, hji.ne']

theorem w991188 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : τ 0 0 ≠ 0) :
    w412481 (w648755 g) τ = w452761 τ := by
  have w557112 : IsUnit (w834333 (w648755 g) τ).det := by
    rw [w274844]
    exact isUnit_iff_ne_zero.2 hτ
  have hmul : w452761 τ * w834333 (w648755 g) τ =
      (w648755 g).toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + (w648755 g).toBlocks₁₂.map ((↑) : ℤ → ℂ) := by
    rw [w219569, w068641]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun i => ?_) i <;>
      simp [w452761, Matrix.one_apply, Fin.succ_ne_zero, Fin.succ_inj] <;> field_simp <;> ring
  rw [w412481, ← hmul, Matrix.mul_nonsing_inv_cancel_right _ _ w557112]

end w439130.w611278
