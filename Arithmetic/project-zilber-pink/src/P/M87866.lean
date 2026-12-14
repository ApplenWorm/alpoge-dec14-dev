import Mathlib

set_option autoImplicit false
set_option linter.all false
namespace w399838.M
open Matrix
theorem w314679 {n r : ℕ} {ι : Type} (E : Matrix ι (Fin n) ℤ) (f : Fin r → ι) (k : Fin r → Fin n) (e : ∀ z, E.submatrix f id *ᵥ z = 0 → E *ᵥ z = 0) :
    ∃ P : Matrix (Fin n) (Fin n) ℤ, (∀ x : Fin n → ℚ, ∃ c : Fin r → ℚ, P.map (Int.cast : ℤ → ℚ) *ᵥ x = ∑ i, c i • fun j => (E (f i) j : ℚ)) ∧
      ∀ i, P.map (Int.cast : ℤ → ℚ) *ᵥ (fun j => (E i j : ℚ)) = ((E.submatrix f k).det.natAbs : ℚ) • fun j => (E i j : ℚ) := by
  obtain ⟨ε, q⟩ := Int.dvd_natAbs.2 (dvd_refl (E.submatrix f k).det)
  generalize (E.submatrix f k).det.natAbs = d at q
  obtain ⟨B, q⟩ : ∃ B : Matrix (Fin n) (Fin r) ℤ, E.submatrix f id * B = (d : ℤ) • 1 :=
    ⟨ε • ((1 : Matrix (Fin n) (Fin n) ℤ).submatrix id k * (E.submatrix f k).adjugate), by
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_one, mul_adjugate, smul_smul, q, mul_comm]⟩
  refine ⟨(B * E.submatrix f id)ᵀ, fun x => ⟨fun i => ∑ j, B j i * x j, funext fun j => ?_⟩, fun i => funext fun j => ?_⟩
  · simp only [mulVec, dotProduct, map_apply, transpose_apply, mul_apply, submatrix_apply, id, Int.cast_sum, Int.cast_mul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _)
  have := congrArg (Int.cast : ℤ → ℚ) (congrFun (e ((d : ℤ) • Pi.single j 1 - (B * E.submatrix f id) *ᵥ Pi.single j 1) (by
    rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, q, Matrix.smul_mul, Matrix.one_mul, mulVec_smul, smul_mulVec, sub_self])) i)
  generalize B * E.submatrix f id = Q at this
  rw [mulVec_sub, mulVec_smul, mulVec_single_one, mulVec_single_one, Pi.sub_apply, Int.cast_sub, Pi.zero_apply, Int.cast_zero, sub_eq_zero] at this
  simpa [mulVec, dotProduct, mul_comm] using this.symm

end w399838.M
