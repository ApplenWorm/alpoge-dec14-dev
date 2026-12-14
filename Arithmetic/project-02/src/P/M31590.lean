module

public import P.M17221

@[expose] public section

open scoped BigOperators TensorProduct
open Filter
noncomputable section
namespace w357961.w898840
universe u

variable {K K' F : Type} [Field K] [Field K'] [Field F] [Algebra K K'] [Algebra K F] [Algebra F K']
  [IsScalarTower K F K'] {W : Type u} [AddCommGroup W] [Module K W] {n ι κ : Type} [Fintype n] [DecidableEq n]

def v724479 (l : K' →ₗ[K] K) : K' ⊗[K] W →ₗ[K] W := (TensorProduct.lid K W).toLinearMap ∘ₗ l.rTensor W

@[simp] theorem w022661 (l : K' →ₗ[K] K) (a : K') (w : W) : v724479 l (a ⊗ₜ[K] w) = l a • w := by simp [v724479]

theorem w573080 (l : K' →ₗ[K] K) (c : K') (y : K' ⊗[K] W) :
    v724479 l (c • y) = v724479 (l ∘ₗ LinearMap.mulLeft K c) y := by
  induction y with
  | add y z hy hz => simp [hy, hz]
  | tmul a w => simp [TensorProduct.smul_tmul']

def v122109 (K' : Type) [Field K'] [Algebra K K'] (x : ι → W) : ι → K' ⊗[K] W := fun i => 1 ⊗ₜ x i

def inj (K' : Type) [Field K'] [Algebra K K'] [Algebra F K'] (b : Module.Basis n K F) (x : ι × n → W) :
    ι → K' ⊗[K] W := fun i => ∑ l, algebraMap F K' (b l) ⊗ₜ x (i, l)

def v489398 (b : Module.Basis n K F) (π : K' →ₗ[F] F) (l : n) : K' →ₗ[K] K := b.coord l ∘ₗ π.restrictScalars K

def w237499 (b : Module.Basis n K F) (π : K' →ₗ[F] F) (y : ι → K' ⊗[K] W) : ι × n → W :=
  fun p => v724479 (v489398 b π p.2) (y p.1)

variable (b : Module.Basis n K F) (π : K' →ₗ[F] F)

omit [Fintype n] [DecidableEq n] in
@[simp] theorem w625403 (l : n) (a : K') : v489398 b π l a = b.repr (π a) l := rfl

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem w538768 (x x' : ι × n → W) : inj K' b (x + x') = inj K' b x + inj K' b x' := by
  funext i
  simp [inj, TensorProduct.tmul_add, Finset.sum_add_distrib]

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem w192115 : inj K' b (0 : ι × n → W) = 0 := by
  funext i
  simp [inj]

omit [Fintype n] [DecidableEq n] in
theorem w350262 (y y' : ι → K' ⊗[K] W) : w237499 b π (y + y') = w237499 b π y + w237499 b π y' := by
  funext p
  simp [w237499]

omit [Fintype n] [DecidableEq n] in
theorem w577736 : w237499 b π (0 : ι → K' ⊗[K] W) = 0 := by
  funext p
  simp [w237499]

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem w408289 (x : ι × n → W) : inj K' b x = ∑ l, algebraMap F K' (b l) • v122109 (K := K) K' fun i => x (i, l) := by
  funext i
  simp [inj, v122109, TensorProduct.smul_tmul', Algebra.smul_def]

def w239487 (b : Module.Basis n K F) (ι : Type) [DecidableEq ι] : Matrix ι (ι × n) F :=
  Matrix.of fun i p => if i = p.1 then b p.2 else 0

omit [IsScalarTower K F K'] [DecidableEq n] in
theorem w878722 [Fintype ι] [DecidableEq ι] (x : ι × n → W) :
    v089970 (K' ⊗[K] W) ((w239487 b ι).map (algebraMap F K')) (v122109 K' x) = inj K' b x := by
  funext i
  simp [w830422, w239487, v122109, inj, Fintype.sum_prod_type, apply_ite (algebraMap F K'), TensorProduct.smul_tmul',
    Algebra.smul_def]

omit [DecidableEq n] in
theorem w959814 (s : F) (w : W) :
    ∑ l, algebraMap F K' (b l) ⊗ₜ[K] (b.repr s l • w) = algebraMap F K' s ⊗ₜ[K] w := by
  conv_rhs => rw [← b.sum_repr s, map_sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]

theorem w679408 [Fintype ι] (t : Matrix κ ι F) (x : ι × n → W) :
    inj K' b (v089970 W (w506487 b t) x) = v089970 (K' ⊗[K] W) (t.map (algebraMap F K')) (inj K' b x) := by
  funext k
  simp only [inj, w830422, w397683, TensorProduct.tmul_sum, Fintype.sum_prod_type, Matrix.map_apply,
    Finset.smul_sum, TensorProduct.smul_tmul', smul_eq_mul, ← map_mul, ← w959814 b (t k _ * _)]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

theorem w915623 (s : F) (y : K' ⊗[K] W) (l : n) :
    v724479 (v489398 b π l) (algebraMap F K' s • y) = ∑ m, Algebra.leftMulMatrix b s l m • v724479 (v489398 b π m) y := by
  induction y with
  | add y z hy hz => simp only [smul_add, map_add, hy, hz, Finset.sum_add_distrib]
  | tmul a w =>
    simp only [TensorProduct.smul_tmul', w022661, w625403, algebraMap_smul, map_smul, smul_smul,
      ← Finset.sum_smul, smul_eq_mul]
    rw [← Algebra.leftMulMatrix_mulVec_repr]
    rfl

theorem w198857 [Fintype ι] (t : Matrix κ ι F) (y : ι → K' ⊗[K] W) :
    w237499 b π (v089970 (K' ⊗[K] W) (t.map (algebraMap F K')) y) = v089970 W (w506487 b t) (w237499 b π y) := by
  funext p
  simp only [w237499, w830422, map_sum, Matrix.map_apply, w915623, w506487, Matrix.of_apply,
    Fintype.sum_prod_type]

theorem w993116 (h : π 1 = 1) (x : ι × n → W) : w237499 b π (inj K' b x) = x := by
  funext p
  have e : ∀ s : F, π (algebraMap F K' s) = s := fun s => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h, smul_eq_mul, mul_one]
  simp [w237499, inj, e, Finsupp.single_apply]

theorem w521891 (F K' : Type) [Field F] [Field K'] [Algebra F K'] : ∃ π : K' →ₗ[F] F, π 1 = 1 :=
  Module.Projective.exists_dual_eq_one F (one_ne_zero : (1 : K') ≠ 0)

omit [DecidableEq n] in
theorem w405655 {J : Type} (c : Module.Basis J F K') (y : K' ⊗[K] W) : ∀ᶠ s : Finset J in atTop,
    ∑ j ∈ s, c j • ∑ l, algebraMap F K' (b l) ⊗ₜ[K] v724479 (v489398 b (c.coord j) l) y = y := by
  induction y with
  | add y z hy hz =>
    filter_upwards [hy, hz] with s e e'
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, smul_add, e, e']
  | tmul a w =>
    filter_upwards [eventually_ge_atTop (c.repr a).support] with s hs
    simp only [w022661, w625403, w959814, TensorProduct.smul_tmul', ← TensorProduct.sum_tmul]
    congr 1
    conv_rhs => rw [← c.linearCombination_repr a, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ hs _ (by simp)]
    simp [Algebra.smul_def, mul_comm]

omit [DecidableEq n] in
theorem w046748 [Finite ι] {S : Submodule K' (ι → K' ⊗[K] W)} {y : ι → K' ⊗[K] W}
    (h : ∀ π : K' →ₗ[F] F, inj K' b (w237499 b π y) ∈ S) : y ∈ S := by
  let c := Module.Basis.ofVectorSpace F K'
  obtain ⟨s, hs⟩ := (eventually_all.2 fun i => w405655 b c (y i)).exists
  have e : ∑ j ∈ s, c j • inj K' b (w237499 b (c.coord j) y) = y := funext fun i => by
    rw [← hs i, Finset.sum_apply]
    rfl
  rw [← e]
  exact S.sum_mem fun j _ => S.smul_mem _ (h _)

end w357961.w898840
