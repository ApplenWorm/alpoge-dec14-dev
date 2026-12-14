module
public import P.M81398

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

variable {ι k : Type*} [Field k]

theorem w286100 (a : ι → k) (s : Finset ι) : (w787782 a s).Monic :=
  monic_prod_of_monic _ _ fun t _ => (monic_X_sub_C (a t)).pow 2

theorem w559465 (a : ι → k) (s : Finset ι) : (w787782 a s).natDegree = 2 * s.card := by
  rw [w787782, natDegree_prod_of_monic _ _ fun t _ => (monic_X_sub_C (a t)).pow 2]
  simp [mul_comm]

private theorem w326597 (a c d : ι → k) (s : Finset ι) {t : ι} (ht : t ∈ s) :
    ((C (c t) + C (d t) * (X - C (a t))) * ∏ u ∈ s.erase t, (X - C (a u)) ^ 2).natDegree ≤
      2 * s.card - 1 := by
  have h1 : (C (c t) + C (d t) * (X - C (a t))).natDegree ≤ 1 := by compute_degree
  have h2 : (∏ u ∈ s.erase t, (X - C (a u)) ^ 2).natDegree = 2 * (s.card - 1) := by
    rw [← Finset.card_erase_of_mem ht]
    exact w559465 a (s.erase t)
  have h3 : 0 < s.card := Finset.card_pos.mpr ⟨t, ht⟩
  refine natDegree_mul_le.trans ?_
  omega

private theorem w421504 (a : ι → k) (s : Finset ι) :
    (X * w787782 a s).natDegree = 2 * s.card + 1 := by
  rw [monic_X.natDegree_mul (w286100 a s), natDegree_X, w559465, add_comm]

private theorem w061397 (a c d : ι → k) (s : Finset ι) :
    (∑ t ∈ s, (C (c t) + C (d t) * (X - C (a t))) * ∏ u ∈ s.erase t, (X - C (a u)) ^ 2).degree <
      (X * w787782 a s).degree := by
  refine degree_lt_degree ?_
  rw [w421504]
  refine (natDegree_sum_le_of_forall_le _ _ fun t ht => w326597 a c d s ht).trans_lt ?_
  omega

theorem w797554 (a c d : ι → k) (s : Finset ι) : (w488802 a c d s).Monic :=
  (monic_X.mul (w286100 a s)).add_of_left (w061397 a c d s)

theorem w604547 (a c d : ι → k) (s : Finset ι) :
    (w488802 a c d s).natDegree = 2 * s.card + 1 := by
  rw [w488802, natDegree_add_eq_left_of_degree_lt (w061397 a c d s),
    w421504]

theorem w074348 (a c d : ι → k) (s : Finset ι) {x : k} (hx : ∀ t ∈ s, x ≠ a t) :
    (w488802 a c d s).eval x = (w787782 a s).eval x * w793944 a c d s x := by
  have hD : ∀ t ∈ s,
      (w787782 a s).eval x = (∏ u ∈ s.erase t, (x - a u) ^ 2) * (x - a t) ^ 2 := by
    intro t ht
    simp only [w787782, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    rw [Finset.prod_erase_mul _ _ ht]
  simp only [w488802, w793944, eval_add, eval_mul, eval_X, eval_finsetSum, eval_prod, eval_pow,
    eval_sub, eval_C]
  rw [mul_add, mul_comm (eval x (w787782 a s)) x, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have hxt : x - a t ≠ 0 := sub_ne_zero.mpr (hx t ht)
  rw [hD t ht]
  field_simp

end w387988.v622112
