import P.M67198

open scoped BigOperators
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module v896959

variable {n ι κ μ : Type} [Fintype n] [DecidableEq n]

theorem w744062 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S) (t : Matrix κ ι ℤ) :
    v110816 b (w837720 S t) = w837720 R (w499643 n t) := by
  ext k i
  simp only [v110816, w499643, w837720, Matrix.of_apply, Matrix.map_apply, map_intCast]
  rw [← Matrix.diagonal_intCast', Matrix.diagonal_apply]
  split_ifs <;> simp

theorem w856571 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype κ] (b : Basis n R S)
    (t : Matrix μ κ S) (s : Matrix κ ι S) : v110816 b (t * s) = v110816 b t * v110816 b s := by
  ext k i
  simp only [v110816, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply,
    Fintype.sum_prod_type]

theorem w181519 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (b : Basis n R S) (t t' : Matrix κ ι S) :
    v110816 b (t + t') = v110816 b t + v110816 b t' := by
  ext k i
  simp [v110816]

omit [Fintype n] in
theorem w805897 (f : κ → ι) : w499643 n (w996693 ℤ f) = w996693 ℤ (Prod.map f (id : n → n)) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [w499643, w996693, Matrix.of_apply, Prod.map, id, Prod.ext_iff]
  by_cases h : c = a <;> by_cases h' : i = f k <;> simp [h, h', eq_comm]

omit [Fintype n] in
theorem w684512 [DecidableEq ι] (q : ℤ) : w499643 n (q • (1 : Matrix ι ι ℤ)) = q • (1 : Matrix (ι × n) (ι × n) ℤ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [w499643, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h : a = c <;> by_cases h' : k = i <;> simp [h, h']

private theorem w967062 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (y : 𝓞 𝔽) (i : Fin (finrank ℚ 𝔽)) :
    b.repr (y : 𝔽) i = (ω.repr y i : ℚ) := by
  have hy : (y : 𝔽) = b.equivFun.symm (fun j => (ω.repr y j : ℚ)) := by
    rw [Basis.equivFun_symm_apply]
    conv_lhs => rw [← ω.sum_repr y]
    change algebraMap (𝓞 𝔽) 𝔽 _ = _
    simp [map_sum, b_eq, Int.cast_smul_eq_zsmul]
  rw [hy, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem w017457 {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (b_eq : ∀ j, b j = ω j) (t : Matrix κ ι (𝓞 𝔽)) :
    v110816 b (v341367 t) = w837720 ℚ (v110816 ω t) := by
  ext k i
  simp only [v110816, v341367, w837720, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, b_eq]
  rw [← w967062 b_eq]
  rfl

end w439130.w906888
