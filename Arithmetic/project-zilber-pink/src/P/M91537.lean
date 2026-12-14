module
public import P.M20477

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

private lemma w068603 (B : Matrix (Fin g) (Fin g) ℤ) :
    (fromBlocks 1 (2 • B) 0 1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).map
        (Int.cast : ℤ → ℂ) =
      fromBlocks 1 (2 • B.map (Int.cast : ℤ → ℂ)) 0 1 := by
  rw [fromBlocks_map]
  congr 1
  · exact Matrix.map_one _ Int.cast_zero Int.cast_one
  · ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, nsmul_eq_mul,
      nsmul_eq_mul]
    push_cast
    rfl
  · exact (Matrix.map_zero _ Int.cast_zero).trans rfl
  · exact Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma w212547 (B : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    w105714 (fromBlocks 1 (2 • B) 0 1) τ = 1 := by
  rw [w105714, w068603, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, zero_mul,
    zero_add]

private lemma w467575 (B : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    w004090 (fromBlocks 1 (2 • B) 0 1) τ = τ + 2 • B.map (Int.cast : ℤ → ℂ) := by
  rw [w004090, w212547, w068603]
  simp

private lemma w595927 (B : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    w905737 n ⬝ᵥ B.map (Int.cast : ℤ → ℂ) *ᵥ w905737 n = ((n ⬝ᵥ B *ᵥ n : ℤ) : ℂ) := by
  simp only [w905737, dotProduct, mulVec, map_apply]
  push_cast
  rfl

private lemma w822949 (B : Matrix (Fin g) (Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    w365219 (τ + 2 • B.map (Int.cast : ℤ → ℂ)) 0 0 z = w365219 τ 0 0 z := by
  unfold w365219
  refine tsum_congr fun n => ?_
  simp only [add_zero]
  have hsplit : w905737 n ⬝ᵥ (τ + 2 • B.map (Int.cast : ℤ → ℂ)) *ᵥ w905737 n =
      w905737 n ⬝ᵥ τ *ᵥ w905737 n + 2 * ((n ⬝ᵥ B *ᵥ n : ℤ) : ℂ) := by
    rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
      w595927, nsmul_eq_mul]
    push_cast
    ring
  have w313712 : exp (Real.pi * I * (2 * ((n ⬝ᵥ B *ᵥ n : ℤ) : ℂ))) = 1 := by
    rw [Complex.exp_eq_one_iff]
    exact ⟨n ⬝ᵥ B *ᵥ n, by ring⟩
  rw [hsplit, mul_add, add_right_comm, Complex.exp_add _ (Real.pi * I * _), w313712, mul_one]

private lemma w869520 : w137641 (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨(isSymm_one).smul I, ?_⟩
  have : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [one_apply, h]
  rw [this]
  exact PosDef.one

theorem w637812 : w349210 := by
  intro g B _
  refine ⟨I • 1, w869520, 1, ?_, ?_⟩
  · intro z
    rw [w467575, w212547, w068603, w822949]
    simp
  · rw [w212547]
    simp

end w439130.w611278

