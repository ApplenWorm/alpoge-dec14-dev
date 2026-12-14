module

public import P.M87874

@[expose] public section

open scoped BigOperators Kronecker
noncomputable section
namespace w357961.w898840
open v747052 v747052.Sub w322504
universe u

section Blocks
variable {R : Type} [CommRing R] {ι κ J J' : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype J']

omit [Fintype κ] in
theorem w710691 {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq J] (t : Matrix κ ι R)
    (x : ι × J → W) (j : J) :
    (fun k => v089970 W (Matrix.blockDiagonal fun _ : J => t) x (k, j)) = v089970 W t fun i => x (i, j) := by
  funext k
  simp [w830422, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]

theorem w069134 {M : v747052.{u} R} [DecidableEq J] (t : Matrix κ ι R) (A : J → M.Sub ι) :
    (Sub.v361912 A).map (Matrix.blockDiagonal fun _ : J => t) = Sub.v361912 fun j => (A j).map t := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact v089462.2 fun j => ⟨_, v089462.1 hx j, (w710691 t x j).symm⟩
  · choose x hx e using fun j => v501117.1 (v089462.1 hy j)
    exact ⟨fun p => x p.2 p.1, v089462.2 hx, funext fun p =>
      (congrFun (w710691 t (fun p => x p.2 p.1) p.2) p.1).trans (congrFun (e p.2) p.1)⟩

theorem w571837 {M : v747052.{u} R} [DecidableEq ι] (P : Matrix J' J R) (A : M.Sub ι) :
    (Sub.v361912 fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) ≤ Sub.v361912 fun _ : J' => A := by
  rintro _ ⟨x, hx, rfl⟩
  refine v089462.2 fun j' => ?_
  have e : (fun i => v089970 M.W ((1 : Matrix ι ι R) ⊗ₖ P) x (i, j')) = ∑ j, P j' j • fun i => x (i, j) := by
    funext i
    simp [w830422, Fintype.sum_prod_type, Matrix.one_apply]
  rw [e]
  exact A.1.sum_mem fun j _ => A.1.smul_mem _ (v089462.1 hx j)

theorem w313411 {M : v747052.{u} R} [DecidableEq ι] [DecidableEq J'] {P : Matrix J' J R} {Q : Matrix J J' R}
    (h : P * Q = 1) (A : M.Sub ι) :
    (Sub.v361912 fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) = Sub.v361912 fun _ : J' => A := by
  refine le_antisymm (w571837 P A) ?_
  rw [← Sub.v117787 (Sub.v361912 fun _ : J' => A), ← Matrix.one_kronecker_one, ← h]
  nth_rw 1 [← Matrix.mul_one (1 : Matrix ι ι R)]
  rw [Matrix.mul_kronecker_mul, ← v708928]
  exact v146988 _ (w571837 Q A)

omit [Fintype κ] [Fintype J] in
theorem w229263 (f : κ → ι) (t : Matrix ι J R) : w996693 R f * t = t.submatrix f id := w079189 f t

omit [Fintype ι] [Fintype J] in
theorem w205431 (t : Matrix J κ R) (e : κ ≃ ι) : t * w996693 R e = t.submatrix id e.symm := by
  ext j i
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i) (fun k _ h => ?_) (by simp)]
  · simp [w996693]
  · simp [w996693, ← e.symm_apply_eq, h.symm]

theorem w675142 {M : w322504.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A : M.Sub ι) : w553964 (A.map t : M.Sub κ) = w553964 A := by
  rw [w361357 t A, v751309 h, inf_bot_eq, w629957, add_zero]

theorem w624807 {M : w322504.{u} R} (e : κ ≃ ι) (A : M.Sub ι) : w553964 (A.map (w996693 R e) : M.Sub κ) = w553964 A := by
  classical
  refine w675142 (s := w996693 R e.symm) ?_ A
  rw [w970506, e.self_comp_symm, w382120]
end Blocks

section w799124
variable {K F E : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
  {n m m' ι κ : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']

def w506487 (b : Module.Basis n K F) (t : Matrix κ ι F) : Matrix (κ × n) (ι × n) K :=
  Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2

theorem w397683 (b : Module.Basis n K F) (t : Matrix κ ι F) (k : κ × n) (i : ι × n) :
    w506487 b t k i = b.repr (t k.1 i.1 * b i.2) k.2 := Algebra.leftMulMatrix_eq_repr_mul _ _ _ _

theorem w097704 (b : Module.Basis n K F) (t : Matrix κ ι K) :
    w506487 b (t.map (algebraMap K F)) = Matrix.blockDiagonal fun _ : n => t := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  simp [w506487, Matrix.blockDiagonal_apply, Matrix.algebraMap_matrix_apply]

variable [Fintype ι] [Fintype κ] {M : w322504.{u} K}

theorem w591219 [DecidableEq ι] [DecidableEq κ] (c : Module.Basis m K E) (c' : Module.Basis m' K E)
    (t : Matrix κ ι E) :
    w506487 c t = ((1 : Matrix κ κ K) ⊗ₖ c.toMatrix c') * w506487 c' t * ((1 : Matrix ι ι K) ⊗ₖ c'.toMatrix c) := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  have h := congrFun₂ (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix c c' c c'
    (Algebra.lmul K E (t k i))) l l'
  simp only [Matrix.mul_apply] at h
  simpa [w506487, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Algebra.leftMulMatrix_apply] using h.symm

theorem w308980 (c : Module.Basis m K E) (c' : Module.Basis m' K E) (t : Matrix κ ι E) (A : M.Sub ι) :
    w553964 (M := M) ((Sub.v361912 fun _ : m => A).map (w506487 c t)) = w553964 (M := M) ((Sub.v361912 fun _ : m' => A).map (w506487 c' t)) := by
  classical
  rw [w591219 c c', ← v708928, ← v708928, w313411 (Module.Basis.toMatrix_mul_toMatrix_flip c' c)]
  refine w675142 (s := (1 : Matrix κ κ K) ⊗ₖ c'.toMatrix c) ?_ _
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.one_kronecker_one]

theorem w218920 [Algebra F E] [IsScalarTower K F E] (b : Module.Basis n K F) (d : Module.Basis m F E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    w553964 (M := M) ((Sub.v361912 fun _ : n × m => A).map (w506487 (b.smulTower d) (t.map (algebraMap F E)))) =
      Fintype.card m * w553964 (M := M) ((Sub.v361912 fun _ : n => A).map (w506487 b t)) := by
  have hA : (Sub.v361912 fun _ : n × m => A).map (w996693 K (Equiv.prodAssoc ι n m)) =
      Sub.v361912 fun _ : m => Sub.v361912 fun _ : n => A := by
    refine Sub.ext fun y => w708436.trans ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact v089462.2 fun j => v089462.2 fun l => v089462.1 hx (l, j)
    · exact ⟨y ∘ (Equiv.prodAssoc ι n m).symm, v089462.2 fun p => v089462.1 (v089462.1 hy p.2) p.1, rfl⟩
  have ht : w996693 K (Equiv.prodAssoc κ n m) * w506487 (b.smulTower d) (t.map (algebraMap F E)) =
      (Matrix.blockDiagonal fun _ : m => w506487 b t) * w996693 K (Equiv.prodAssoc ι n m) := by
    rw [w229263, w205431]
    ext ⟨⟨k, l⟩, j⟩ ⟨i, l', j'⟩
    simp [w506487, Algebra.smulTower_leftMulMatrix_algebraMap, Matrix.blockDiagonal_apply]
  rw [← w624807 (Equiv.prodAssoc κ n m), v708928, ht, ← v708928, hA, w069134, w476142]
  simp

theorem w243546 (φ : F →ₐ[K] E) (b : Module.Basis n K F) (c : Module.Basis m K E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * w553964 (M := M) ((Sub.v361912 fun _ : m => A).map (w506487 c (t.map φ))) =
      Fintype.card m * w553964 (M := M) ((Sub.v361912 fun _ : n => A).map (w506487 b t)) := by
  let _ : Algebra F E := φ.toAlgebra
  have : IsScalarTower K F E := .of_algHom φ
  have : Module.Finite K E := .of_basis c
  have : Module.Finite F E := .of_restrictScalars_finite K F E
  let d := Module.finBasis F E
  have card : Fintype.card m = Fintype.card n * Fintype.card (Fin (Module.finrank F E)) := by
    rw [← Fintype.card_prod, Fintype.card_congr (c.indexEquiv (b.smulTower d))]
  rw [w308980 c (b.smulTower d), card, Nat.cast_mul, mul_assoc]
  exact congrArg _ (w218920 b d t A)

theorem w978505 (b : Module.Basis n K F) (t : Matrix κ ι F) (U : ι → M.Sub Unit) :
    (Sub.v361912 fun _ : n => Sub.v361912 U).map (w506487 b (Matrix.of fun k (p : Unit × ι) => t k p.2)) =
      (⨆ p : ι × n, Sub.v345744 (fun r => w506487 b t r p) (U p.1) : M.Sub (κ × n)) := by
  have hU : (Sub.v361912 fun p : ι × n => U p.1).map (w996693 K (Equiv.prodAssoc Unit ι n)) =
      Sub.v361912 fun _ : n => Sub.v361912 U := by
    refine Sub.ext fun y => w708436.trans ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact v089462.2 fun l => v089462.2 fun i => v089462.1 hx (i, l)
    · exact ⟨y ∘ (Equiv.prodAssoc Unit ι n).symm, v089462.2 fun p => v089462.1 (v089462.1 hy p.2) p.1, rfl⟩
  rw [w191203, ← hU, v708928, w205431]
  rfl
end w799124

end w357961.w898840
