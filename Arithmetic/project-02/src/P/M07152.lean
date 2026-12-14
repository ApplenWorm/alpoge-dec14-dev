import Mathlib.RingTheory.PowerBasis
import P.M87860

namespace w595962.w325710

open Polynomial

variable {s : ℕ} {f : Fin (s + 1) → ℤ}

private def w697876 : w507421 f →ₗ[ℚ] Fin (s + 1) → ℚ where
  toFun x i := x.1 i 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem w328784 (x y : w507421 f) (i : Fin (s + 1)) :
    w697876 (x * y) i = ∑ k, x.1 i k * w697876 y k :=
  Matrix.mul_apply (M := x.1) (N := y.1)

private theorem w922750 : ∀ (n : ℕ) (h : n < s + 1), w697876 (v485831 f ^ n) = Pi.single ⟨n, h⟩ 1
  | 0, _ => funext fun i => by
    rw [pow_zero, Pi.single_apply]
    exact Matrix.one_apply
  | n + 1, h => funext fun i => by
    have ne : (⟨n, by omega⟩ : Fin (s + 1)) ≠ Fin.last s := Fin.ne_of_val_ne (by simp; omega)
    rw [pow_succ', w328784, w922750 n (by omega)]
    simp [Pi.single_apply, v485831, w294354, ne, Fin.ext_iff (a := i)]

private theorem w781314 (x : w507421 f) (i j : Fin (s + 1)) :
    w697876 (x * v485831 f ^ j.1) i = x.1 i j := by
  rw [w328784, w922750 _ j.2]
  simp [Pi.single_apply]

private theorem w010734 : Function.Injective (w697876 (f := f)) := fun x y h =>
  Subtype.ext (Matrix.ext fun i j => by
    rw [← w781314, ← w781314, mul_comm x, mul_comm y, w328784, w328784, h])

private theorem w291907 (v : Fin (s + 1) → ℚ) : w697876 (∑ i, v i • v485831 f ^ i.1) = v := by
  rw [map_sum]
  simp only [map_smul, w922750 _ (Fin.isLt _), ← Pi.single_smul, smul_eq_mul, mul_one, Fin.eta]
  exact Finset.univ_sum_single v

private noncomputable def v469795 : Module.Basis (Fin (s + 1)) ℚ (w507421 f) :=
  .ofEquivFun (.ofBijective w697876 ⟨w010734, fun v => ⟨_, w291907 v⟩⟩)

private theorem v347110 (x : w507421 f) (i : Fin (s + 1)) : v469795.repr x i = w697876 x i := rfl

private theorem v834984 (i : Fin (s + 1)) : v469795 i = v485831 f ^ i.1 :=
  w010734 (funext fun j => by
    rw [← v347110, Module.Basis.repr_self, w922750 _ i.2, Finsupp.single_eq_pi_single])

private theorem w110860 (i : Fin (s + 1)) : w697876 (v485831 f ^ (s + 1)) i = f i := by
  rw [pow_succ']
  exact (w781314 (v485831 f) i (Fin.last s)).trans (ite_eq_left rfl)

theorem w078246 : v485831 f ^ (s + 1) = ∑ i, f i • v485831 f ^ i.1 := by
  refine (w010734 ((funext w110860).trans (w291907 fun i => (f i : ℚ)).symm)).trans
    ?_
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, zsmul_eq_mul, map_intCast]

theorem w131276 (v : Fin (s + 1) → ℚ) (j : Fin (s + 1)) :
    (∑ i, v i • v485831 f ^ i.1 : w507421 f).1 j 0 = v j :=
  congrFun (w291907 v) j

theorem w235847 (x : w507421 f) : v251235 (v485831 f) x = x :=
  w010734 (w291907 _)

theorem w026673 {A : Type} [CommRing A] [Algebra ℚ A] {r : A} (h : r ^ (s + 1) = ∑ i,
    f i • r ^ i.1) :
    ∃ ψ : w507421 f →ₐ[ℚ] A, ψ (v485831 f) = r ∧ ∀ x, ψ x = ∑ i, x.1 i 0 • r ^ i.1 := by
  let powers : PowerBasis ℚ (w507421 f) := ⟨v485831 f, s + 1, v469795, v834984⟩
  have zero : aeval r (minpoly ℚ powers.gen) = 0 := by
    rw [← PowerBasis.minpolyGen_eq, PowerBasis.minpolyGen]
    simp only [map_sub, map_pow, aeval_X, map_sum, map_mul, aeval_C, ← Algebra.smul_def]
    refine sub_eq_zero.2 (h.trans (Finset.sum_congr rfl fun i _ => ?_))
    rw [← Int.cast_smul_eq_zsmul ℚ, ← w110860]
    rfl
  have gen : powers.lift r zero (v485831 f) = r := powers.lift_gen r zero
  refine ⟨powers.lift r zero, gen, fun x => ?_⟩
  conv_lhs => rw [← w235847 x, v251235]
  simp only [map_sum, map_smul, map_pow, gen]

theorem v059528 : ∃ b : Module.Basis (Fin (s + 1)) ℚ (w507421 f), (∀ i, b i = v485831 f ^ i.1) ∧
    ∀ x, Algebra.leftMulMatrix b x = x.1 :=
  ⟨v469795, v834984, fun x => Matrix.ext fun i j => by
    rw [Algebra.leftMulMatrix_eq_repr_mul, v347110, v834984, w781314]⟩

end w595962.w325710
