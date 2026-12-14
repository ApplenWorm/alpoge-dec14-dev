module
public import Mathlib

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace w439130.w250134

private lemma w950132 {R ι : Type*} [CommRing R] [Fintype ι] (z : ι → R)
    {k : ℕ} (hk : k ≤ Fintype.card ι) :
    (∏ a, (X - C (z a))).coeff (Fintype.card ι - k) =
      (-1) ^ k * MvPolynomial.aeval z (MvPolynomial.esymm ι R k) := by
  have hP : ∏ a, (X - C (z a)) = ((Finset.univ.val.map z).map fun t => X - C t).prod := by
    rw [Multiset.map_map]; rfl
  rw [hP, Multiset.prod_X_sub_C_coeff _ (by simp), MvPolynomial.aeval_esymm_eq_multiset_esymm]
  simp [Nat.sub_sub_self hk]

theorem w794107 {R ι : Type*} [CommRing R] [Fintype ι] (z : ι → R) {j : ℕ}
    (hj : j ≤ Fintype.card ι) :
    ∑ i ∈ Finset.range j, (∏ a, (X - C (z a))).coeff (Fintype.card ι - i) * ∑ a, z a ^ (j - i) =
      -(j : R) * (∏ a, (X - C (z a))).coeff (Fintype.card ι - j) := by
  have key := congrArg (MvPolynomial.aeval z) (MvPolynomial.mul_esymm_eq_sum ι R j)
  simp only [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, lt_irrefl, ite_false, add_zero, map_mul, map_natCast, map_pow, map_neg,
    map_one, map_sum, apply_ite (MvPolynomial.aeval z), map_zero, MvPolynomial.psum,
    MvPolynomial.aeval_X] at key
  rw [w950132 z hj]
  have hS : ∑ i ∈ Finset.range j, (∏ a, (X - C (z a))).coeff (Fintype.card ι - i) *
      ∑ a, z a ^ (j - i) = ∑ i ∈ Finset.range j, (if i < j then (-1) ^ i *
        MvPolynomial.aeval z (MvPolynomial.esymm ι R i) * ∑ a, z a ^ (j - i) else 0) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [w950132 z (by omega)]
    simp only [hi', ↓reduceIte]
  rw [hS]
  calc _ = (-1) ^ (j + 1) * ((-1) ^ (j + 1) * ∑ i ∈ Finset.range j, (if i < j then (-1) ^ i *
        MvPolynomial.aeval z (MvPolynomial.esymm ι R i) * ∑ a, z a ^ (j - i) else 0)) := by
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
    _ = _ := by rw [← key]; ring

theorem w365340 {ι : Type*} [Fintype ι] (z : ι → ℂ) {M : ℝ} (w646646 : 0 ≤ M)
    (hM : ∀ a, ‖z a‖ ≤ M) (j : ℕ) :
    ‖(∏ a, (X - C (z a))).coeff j‖ ≤ 2 ^ Fintype.card ι * M ^ (Fintype.card ι - j) := by
  rcases lt_or_ge (Fintype.card ι) j with hj | hj
  · rw [coeff_eq_zero_of_natDegree_lt (by simpa using hj), norm_zero]
    positivity
  set k := Fintype.card ι - j with hk
  have hjk : j = Fintype.card ι - k := by omega
  rw [hjk, w950132 z (by omega), norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, MvPolynomial.esymm, map_sum]
  calc _ ≤ ∑ t ∈ Finset.powersetCard k Finset.univ, ‖MvPolynomial.aeval z (∏ i ∈ t, MvPolynomial.X i)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ t ∈ Finset.powersetCard k (Finset.univ : Finset ι), M ^ k := by
        refine Finset.sum_le_sum fun t ht => ?_
        rw [map_prod, norm_prod, ← (Finset.mem_powersetCard.1 ht).2, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by simpa using hM i
    _ = (Fintype.card ι).choose k * M ^ k := by simp
    _ ≤ 2 ^ Fintype.card ι * M ^ k := by
        gcongr
        exact_mod_cast Nat.choose_le_two_pow _ _

end w439130.w250134
