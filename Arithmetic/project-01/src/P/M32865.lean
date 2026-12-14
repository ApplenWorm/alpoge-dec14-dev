module

public import P.M97218

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace w606751.w153885

open Matrix

theorem w306662 {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℤ).map ((↑) : ℤ → ℂ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem w871287 {n : Type*} :
    (0 : Matrix n n ℤ).map ((↑) : ℤ → ℂ) = 0 :=
  Matrix.map_zero _ Int.cast_zero

theorem w938945 {n : Type*} (M N : Matrix n n ℤ) :
    (M - N).map ((↑) : ℤ → ℂ) = M.map (↑) - N.map (↑) :=
  Matrix.map_sub _ Int.cast_sub M N

theorem w982672 {n : Type*} (M : Matrix n n ℤ) :
    (-M).map ((↑) : ℤ → ℂ) = -M.map (↑) :=
  Matrix.map_neg _ Int.cast_neg M

theorem w986457 {n : Type*} [Fintype n] (M N : Matrix n n ℤ) :
    (M * N).map ((↑) : ℤ → ℂ) = M.map (↑) * N.map (↑) :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

def w072070 (g : ℕ) (k : ℤ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  fromBlocks 1 (single 0 0 k) 0 1

theorem w000197 (g : ℕ) (k : ℤ) :
    w072070 g k ∈ symplecticGroup (Fin (g + 1)) ℤ := by
  rw [w072070, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, ?_, by simp⟩
  simp [transpose_single]

theorem w775076 : w978262 := by
  intro g k
  refine ⟨w072070 g k, w000197 g k, fun τ => ?_⟩
  simp only [v089970, v198511, w072070, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, w306662, w871287,
    zero_mul, zero_add, one_mul, inv_one, mul_one]
  congr 1
  ext i j
  by_cases h : (0 = i ∧ 0 = j) <;> simp [single_apply, h]

def w314993 {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks Uᵀ 0 0 U⁻¹

theorem w865346 {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    w314993 U ∈ symplecticGroup (Fin g) ℤ := by
  rw [w314993, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, by simp, ?_⟩
  simp [mul_nonsing_inv U hU]

theorem w812679 : v522967 := by
  intro g U hU
  refine ⟨w314993 U, w865346 U hU, fun τ => ?_⟩
  have hinv : (U⁻¹.map ((↑) : ℤ → ℂ))⁻¹ = U.map ((↑) : ℤ → ℂ) := by
    apply inv_eq_left_inv
    rw [← w986457, mul_nonsing_inv U hU, w306662]
  simp only [v089970, v198511, w314993, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, w871287, zero_mul, zero_add, add_zero, hinv,
    transpose_map]

def w540335 (g : ℕ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ := single 0 0 1

theorem w397206 (g : ℕ) : (w540335 g)ᵀ = w540335 g := by
  simp [w540335, transpose_single]

theorem w405900 (g : ℕ) : w540335 g * w540335 g = w540335 g := by
  simp [w540335]

def w500910 (g : ℕ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  fromBlocks (1 - w540335 g) (-w540335 g) (w540335 g) (1 - w540335 g)

theorem w074729 (g : ℕ) : w500910 g ∈ symplecticGroup (Fin (g + 1)) ℤ := by
  have hE := w405900 g
  rw [w500910, SymplecticGroup.fromBlocks_mem_iff]
  simp only [transpose_sub, transpose_one, transpose_neg, w397206]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [mul_sub, sub_mul, mul_neg, neg_mul, one_mul, mul_one, hE] <;> abel

def w851652 {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  of fun i j => if i = 0 then τ 0 j else (1 : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) i j

theorem w041506 (g : ℕ) : (w540335 g).map ((↑) : ℤ → ℂ) = single 0 0 1 := by
  ext i j
  by_cases h : (0 = i ∧ 0 = j) <;> simp [w540335, single_apply, h]

theorem w764178 {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    v198511 (w500910 g) τ = w851652 τ := by
  have h1 : (1 - w540335 g).map ((↑) : ℤ → ℂ) = 1 - single 0 0 1 := by
    rw [w938945, w306662, w041506]
  rw [v198511, w500910, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, w041506, h1]
  ext i j
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj
      simp [w851652]
    · simp [w851652, hj, one_apply_ne' hj, single_apply, Ne.symm hj]
  · simp [w851652, hi, single_mul_apply_of_ne (h := hi), single_apply, Ne.symm hi]

theorem w988752 {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : (w851652 τ).det = τ 0 0 := by
  have hU : (w851652 τ).IsUpperTriangular := by
    intro i j hij
    have hi : i ≠ 0 := by
      rintro rfl
      exact absurd hij (Fin.not_lt_zero j)
    have hij' : i ≠ j := fun h => (lt_irrefl j) (h ▸ hij)
    simp [w851652, hi, one_apply_ne hij']
  rw [det_of_isUpperTriangular hU, Fin.prod_univ_succ]
  simp [w851652, Fin.succ_ne_zero]

theorem w182523 {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (i j : Fin (g + 1)) :
    ((1 - single 0 0 1 : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) * τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) i j =
      if i = 0 then 0 else τ i j := by
  rw [sub_mul, one_mul, Matrix.sub_apply]
  by_cases hi : i = 0
  · subst hi
    simp
  · simp [hi, single_mul_apply_of_ne (h := hi)]

theorem w476699 {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (h : τ 0 0 ≠ 0) :
    v421674 τ * w851652 τ =
      (1 - w540335 g).map ((↑) : ℤ → ℂ) * τ + (-w540335 g).map ((↑) : ℤ → ℂ) := by
  have h1 : (1 - w540335 g).map ((↑) : ℤ → ℂ) = 1 - single 0 0 1 := by
    rw [w938945, w306662, w041506]
  have h2 : (-w540335 g).map ((↑) : ℤ → ℂ) = -single 0 0 1 := by
    rw [w982672, w041506]
  rw [h1, h2]
  ext i j
  rw [Matrix.add_apply, w182523, mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [v421674, w851652, Fin.succ_ne_zero]
    field_simp
  · simp [v421674, w851652, Fin.succ_ne_zero, one_apply, sub_mul, single_apply, (Fin.succ_ne_zero j').symm]
    field_simp
    ring
  · simp [v421674, w851652, Fin.succ_ne_zero, sub_mul, single_apply, (Fin.succ_ne_zero i').symm]
    field_simp
  · simp [v421674, w851652, Fin.succ_ne_zero, one_apply, sub_mul, single_apply, (Fin.succ_ne_zero j').symm, (Fin.succ_ne_zero i').symm]
    field_simp
    ring

theorem w846762 : v097845 := by
  intro g
  refine ⟨w500910 g, w074729 g, fun τ => ⟨?_, fun h => ?_⟩⟩
  · rw [w764178, w988752]
  · have w557112 : IsUnit (w851652 τ).det := by
      rw [w988752]
      exact Ne.isUnit h
    rw [v089970, w764178, w500910, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
      ← w476699 τ h]
    exact mul_nonsing_inv_cancel_right _ _ w557112

end w606751.w153885
