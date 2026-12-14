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
theorem w710691 {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq J]
    (t : Matrix κ ι R) (x : ι × J → W) (j : J) :
    (fun k => v089970 W (Matrix.blockDiagonal fun _ : J => t) x (k, j)) =
      v089970 W t fun i => x (i, j) := by
  funext k
  simp [w830422, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, ite_smul]

theorem w069134 {M : v747052.{u} R} [DecidableEq J] (t : Matrix κ ι R) (A : J → M.Sub ι) :
    (Sub.v361912 A).map (Matrix.blockDiagonal fun _ : J => t) = Sub.v361912 fun j => (A j).map t := by
  ext y
  simp only [v501117, v089462]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨x, hx, rfl⟩ j
    exact ⟨_, hx j, (w710691 t x j).symm⟩
  choose x hx hxy using h
  exact ⟨fun p => x p.2 p.1, hx, funext fun ⟨k, j⟩ =>
    (congrFun (w710691 t _ j) k).trans (congrFun (hxy j) k)⟩

theorem w571837 {M : v747052.{u} R} [DecidableEq ι] (P : Matrix J' J R) (A : M.Sub ι) :
    (Sub.v361912 fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) ≤ Sub.v361912 fun _ : J' => A := by
  refine w122697.2 fun x hx => v205885.2 (v089462.2 fun j' => ?_)
  convert Submodule.sum_mem _ (t := Finset.univ) fun j _ =>
    Submodule.smul_mem _ (P j' j) (v089462.1 hx j) using 1
  funext k
  simp [w830422, Fintype.sum_prod_type, Matrix.one_apply, ite_smul, Finset.sum_apply]

theorem w313411 {M : v747052.{u} R} [DecidableEq ι] [DecidableEq J'] {P : Matrix J' J R}
    {Q : Matrix J J' R}
    (h : P * Q = 1) (A : M.Sub ι) :
    (Sub.v361912 fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) = Sub.v361912 fun _ : J' => A := by
  refine le_antisymm (w571837 P A) ?_
  have := v146988 ((1 : Matrix ι ι R) ⊗ₖ P) (w571837 Q A)
  rwa [v708928, ← Matrix.mul_kronecker_mul, Matrix.one_mul, h, Matrix.one_kronecker_one,
    Sub.v117787] at this

omit [Fintype κ] [Fintype J] in
theorem w229263 (f : κ → ι) (t : Matrix ι J R) : w996693 R f * t = t.submatrix f id := by
  ext k j
  rw [Matrix.mul_apply, Finset.sum_eq_single (f k)] <;> simp +contextual [w996693]

omit [Fintype ι] [Fintype J] in
theorem w205431 (t : Matrix J κ R) (e : κ ≃ ι) : t * w996693 R e = t.submatrix id e.symm := by
  ext j i
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i)] <;>
    simp +contextual [w996693, Equiv.eq_symm_apply, eq_comm]

theorem w675142 {M : w322504.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R}
    (h : s * t = 1)
    (A : M.Sub ι) : w553964 (A.map t : M.Sub κ) = w553964 A := by
  rw [w361357 t A, v747052.Sub.v751309 h, inf_bot_eq, w629957, add_zero]

theorem w624807 {M : w322504.{u} R} (e : κ ≃ ι) (A : M.Sub ι) :
    w553964 (A.map (w996693 R e) : M.Sub κ) = w553964 A := by
  classical
  exact w675142 (s := w996693 R e.symm) (by rw [w970506, e.self_comp_symm, w382120]) A
end Blocks

section Reindex
variable {R : Type} [CommRing R] {M : v747052.{u} R} {ι J J' : Type} [Fintype ι] [Fintype J] [Fintype J']

private theorem w981160 (B : J → J' → M.Sub ι) :
    (Sub.v361912 fun p : J' × J => B p.2 p.1).map (w996693 R (Equiv.prodAssoc ι J' J)) =
      Sub.v361912 fun j => Sub.v361912 fun j' => B j j' := by
  ext y
  simp only [w708436, v089462]
  refine ⟨?_, fun h => ⟨y ∘ (Equiv.prodAssoc ι J' J).symm, fun p => h p.2 p.1, by funext; simp⟩⟩
  rintro ⟨x, hx, rfl⟩ j j'
  exact hx (j', j)
end Reindex

section w799124
variable {K F E : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
  {n m m' ι κ : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m']

def w506487 (b : Module.Basis n K F) (t : Matrix κ ι F) : Matrix (κ × n) (ι × n) K :=
  Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2

theorem w397683 (b : Module.Basis n K F) (t : Matrix κ ι F) (k : κ × n) (i : ι × n) :
    w506487 b t k i = b.repr (t k.1 i.1 * b i.2) k.2 := by
  simp [w506487, Algebra.leftMulMatrix_eq_repr_mul]

theorem w097704 (b : Module.Basis n K F) (t : Matrix κ ι K) :
    w506487 b (t.map (algebraMap K F)) = Matrix.blockDiagonal fun _ : n => t := by
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases hac : a = c <;>
    simp [w397683, Matrix.blockDiagonal_apply, ← Algebra.smul_def, hac]

variable [Fintype ι] [Fintype κ] {M : w322504.{u} K}

theorem w591219 [DecidableEq ι] [DecidableEq κ] (c : Module.Basis m K E)
    (c' : Module.Basis m' K E) (t : Matrix κ ι E) :
    w506487 c t = ((1 : Matrix κ κ K) ⊗ₖ c.toMatrix c') * w506487 c' t *
      ((1 : Matrix ι ι K) ⊗ₖ c'.toMatrix c) := by
  have key : ∀ x : E, Algebra.leftMulMatrix c x =
      c.toMatrix c' * Algebra.leftMulMatrix c' x * c'.toMatrix c := fun x => by
    rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply,
      basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  ext ⟨k, a⟩ ⟨i, d⟩
  simp only [w506487, Matrix.of_apply, key]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, Finset.sum_ite_irrel]

theorem w308980 (c : Module.Basis m K E) (c' : Module.Basis m' K E) (t : Matrix κ ι E)
    (A : M.Sub ι) :
    w553964 (M := M) ((Sub.v361912 fun _ : m => A).map (w506487 c t)) =
      w553964 (M := M) ((Sub.v361912 fun _ : m' => A).map (w506487 c' t)) := by
  classical
  have h₁ := Module.Basis.toMatrix_mul_toMatrix_flip c' c
  rw [w591219 c c' t, ← v708928, ← v708928, w313411 h₁,
    w675142 (by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, h₁, Matrix.one_kronecker_one])]

theorem w218920 [Algebra F E] [IsScalarTower K F E] (b : Module.Basis n K F)
    (d : Module.Basis m F E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    w553964 (M := M) ((Sub.v361912 fun _ : n × m => A).map (w506487 (b.smulTower d) (t.map (algebraMap F E)))) =
      Fintype.card m * w553964 (M := M) ((Sub.v361912 fun _ : n => A).map (w506487 b t)) := by
  have w841431 : w506487 (b.smulTower d) (t.map (algebraMap F E)) =
      w996693 K (Equiv.prodAssoc κ n m).symm * Matrix.blockDiagonal (fun _ : m => w506487 b t) *
        w996693 K (Equiv.prodAssoc ι n m) := by
    rw [w229263, w205431]
    ext ⟨k, a, p⟩ ⟨i, a', p'⟩
    have hx : algebraMap F E (t k i) * (b a' • d p') = (t k i * b a') • d p' := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
    by_cases hp : p = p' <;>
      simp [w397683, Module.Basis.smulTower_repr, hx, Matrix.blockDiagonal_apply, hp]
  rw [w841431, ← v708928, ← v708928, w624807,
    w981160 (fun (_ : m) (_ : n) => A), w069134, w476142]
  simp

theorem w243546 (φ : F →ₐ[K] E) (b : Module.Basis n K F) (c : Module.Basis m K E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * w553964 (M := M) ((Sub.v361912 fun _ : m => A).map (w506487 c (t.map φ))) =
      Fintype.card m * w553964 (M := M) ((Sub.v361912 fun _ : n => A).map (w506487 b t)) := by
  let _ : Algebra F E := φ.toRingHom.toAlgebra
  have : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  have : Module.Finite K E := Module.Finite.of_basis c
  have : Module.Finite F E := Module.Finite.of_restrictScalars_finite K F E
  let d := Module.finBasis F E
  rw [show t.map φ = t.map (algebraMap F E) from rfl, w308980 c (b.smulTower d),
    w218920, ← Module.finrank_eq_card_basis c,
    Module.finrank_eq_card_basis (b.smulTower d), Fintype.card_prod]
  push_cast
  ring

theorem w978505 (b : Module.Basis n K F) (t : Matrix κ ι F) (U : ι → M.Sub Unit) :
    (Sub.v361912 fun _ : n => Sub.v361912 U).map (w506487 b (Matrix.of fun k (p : Unit × ι) => t k p.2)) =
      (⨆ p : ι × n, Sub.v345744 (fun r => w506487 b t r p) (U p.1) : M.Sub (κ × n)) := by
  classical
  have w841431 : w506487 b (Matrix.of fun k (p : Unit × ι) => t k p.2) =
      (Matrix.of fun r (q : Unit × (ι × n)) => w506487 b t r q.2) *
        w996693 K (Equiv.prodAssoc Unit ι n).symm := by
    rw [w205431]
    ext ⟨k, a⟩ ⟨⟨u, i⟩, c⟩
    simp [w506487]
  rw [w841431, ← w981160 (M := M.tov747052) fun (_ : n) => U, v708928, Matrix.mul_assoc,
    w970506, Equiv.self_comp_symm, w382120, Matrix.mul_one]
  exact (w322504.w191203 (w506487 b t) fun p => U p.1).symm
end w799124

end w357961.w898840
