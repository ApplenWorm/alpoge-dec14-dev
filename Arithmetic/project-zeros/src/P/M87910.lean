module
public import P.M21319

@[expose] public section

noncomputable section
open scoped BigOperators
namespace w883580.Field
open w357961

attribute [local instance 2000] Pi.Function.module v747052.mod

def v405338 {O D : Type} [CommRing O] (_ω : Module.Basis D ℤ O) (W : Type) : Type := D → W

instance w310502 {O D : Type} [CommRing O] (ω : Module.Basis D ℤ O) (W : Type) [AddCommGroup W] :
    AddCommGroup (v405338 ω W) :=
  inferInstanceAs (AddCommGroup (D → W))

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O)
  (W : Type) [AddCommGroup W] [Module ℤ W] {κ κ' : Type} [Fintype κ] [Fintype κ']

instance w913235 : Module O (v405338 ω W) where
  smul a w := v089970 W (Algebra.leftMulMatrix ω a) w
  one_smul w := by
    change v089970 W (Algebra.leftMulMatrix ω 1) w = w
    rw [map_one]
    exact v834731 w
  mul_smul a b w := by
    change v089970 W (Algebra.leftMulMatrix ω (a * b)) w =
      v089970 W (Algebra.leftMulMatrix ω a) (v089970 W (Algebra.leftMulMatrix ω b) w)
    rw [map_mul]
    exact w963817 _ _ w
  smul_zero a := map_zero (v089970 W (Algebra.leftMulMatrix ω a))
  smul_add a w w' := map_add (v089970 W (Algebra.leftMulMatrix ω a)) w w'
  add_smul a b w := by
    change v089970 W (Algebra.leftMulMatrix ω (a + b)) w =
      v089970 W (Algebra.leftMulMatrix ω a) w + v089970 W (Algebra.leftMulMatrix ω b) w
    rw [map_add]
    exact w228837 _ _ w
  zero_smul w := by
    change v089970 W (Algebra.leftMulMatrix ω 0) w = 0
    rw [map_zero]
    exact w237600 w

def w415405 (κ : Type) : (κ → v405338 ω W) ≃ₗ[ℤ] (κ × D → W) where
  toFun x p := x p.1 p.2
  invFun y k := fun d => y (k, d)
  map_add' _ _ := rfl
  map_smul' n x := by
    funext p
    exact (int_smul_eq_zsmul inferInstance n (x p.1 p.2)).symm
  left_inv _ := rfl
  right_inv _ := rfl

theorem w827455 (x : κ → v405338 ω W) (k : κ) (d : D) : w415405 ω W κ x (k, d) = x k d :=
  rfl

theorem w164920 (t : Matrix κ' κ O) (x : κ → v405338 ω W) :
    w415405 ω W κ' (v089970 (v405338 ω W) t x) = v089970 W (v675756 ω t) (w415405 ω W κ x) := by
  funext p
  obtain ⟨k, d⟩ := p
  rw [w830422, Fintype.sum_prod_type, w827455, w830422]
  change (∑ i, (v089970 W (Algebra.leftMulMatrix ω (t k i)) (x i) : D → W)) d = _
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (w830422 (Algebra.leftMulMatrix ω (t k i)) (x i : D → W) d).trans ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  rfl

theorem w337018 (t : Matrix κ' κ ℤ) (x : κ → v405338 ω W) :
    v089970 (v405338 ω W) (tov129527 t : Matrix κ' κ O) x = v089970 (v405338 ω W) t x := by
  funext k
  rw [w830422, w830422]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((t k i : ℤ) : O) • x i = t k i • x i
  exact Int.cast_smul_eq_zsmul O (t k i) (x i)

theorem w389584 [DecidableEq κ] (a : O) (x : κ → v405338 ω W) :
    w415405 ω W κ (a • x) = v089970 W (v675756 ω (a • (1 : Matrix κ κ O))) (w415405 ω W κ x) := by
  rw [← w164920, w744018, v834731]

theorem w028642 (a : O) (t : Matrix κ' κ ℤ) (x : κ → v405338 ω W) :
    a • v089970 (v405338 ω W) t x = v089970 (v405338 ω W) t (a • x) := by
  rw [← w337018, ← w337018]
  exact ((v089970 (v405338 ω W) (tov129527 t : Matrix κ' κ O)).map_smul a x).symm

end w883580.Field
