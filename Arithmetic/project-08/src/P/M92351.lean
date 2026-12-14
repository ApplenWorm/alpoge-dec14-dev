module
public import P.M04352

@[expose] public section

namespace w387988.w875162.w445806

open Matrix MvPolynomial

namespace w831915

variable {p : ℕ}

private theorem v146419 {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : IsUnit g) :
    Function.Injective (· ᵥ* g) := by
  intro x y hxy
  have w557112 : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp hg
  have h := congrArg (· ᵥ* g⁻¹) hxy
  simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv g w557112] using h

private theorem w833985 (m g : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : Fin 2) :
    (m * g) i = m i ᵥ* g := by
  funext j
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

private theorem w072599 (g : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h : Fin 2 → ZMod 2) (v : Fin 2 → ZMod p) :
    w129967 g ∘ w559459 h v = w559459 h (v ᵥ* g) := by
  funext i
  fin_cases i <;> rfl

private theorem w221691 (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : Fin 2 → ZMod 2)
    (v : Fin 2 → ZMod p) (P : MvPolynomial (Fin 3) ℤ) :
    rename (w129967 g) (rename (w559459 h v) P) = rename (w559459 h (v ᵥ* g)) P := by
  rw [rename_rename, w072599]

end w831915

open w831915 in
theorem w991811 : w831915 := by
  intro p _ Q N S b a k g hg hS
  have hinj := v146419 hg
  obtain ⟨u, rfl⟩ := hg
  unfold w231546
  rw [map_sum]
  apply Fintype.sum_equiv (Units.mulRight u)
  intro m
  simp only [Units.mulRight_apply, map_mul, map_sum, map_sub, map_pow, map_natCast, map_ofNat,
    algHom_C, rename_X, w221691, w833985]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hS i m, Finset.sum_image fun x _ y _ hxy => hinj hxy]
  rfl
end w387988.w875162.w445806
