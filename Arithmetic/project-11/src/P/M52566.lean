import P.M93716
import P.M40876

noncomputable section
namespace w403962.w897473
open Polynomial w439130.D

section Weight
variable {K : Type} [Field K]

private theorem w040460 {σ : Type} (p : MvPolynomial σ K) (n : ℕ) :
    p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) n ↔ p.IsHomogeneous n := by
  have hw (d : σ →₀ ℕ) :
      Finsupp.weight (fun _ => (1 : ℤ)) d = (Finsupp.weight (1 : σ → ℕ) d : ℤ) := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  refine ⟨fun h d hd => ?_, fun h d hd => ?_⟩
  · exact_mod_cast (hw d).symm.trans (h hd)
  · rw [hw, h hd]

def w916944 (a : ℕ) (n : ℤ) (u : (w387038 K)[X]) : Prop :=
  ∀ i : ℕ, (u.coeff i).IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n - a * i)

namespace w916944
variable {a : ℕ}

theorem v665726 (n : ℤ) : w916944 a n (0 : (w387038 K)[X]) := fun i => by
  rw [coeff_zero]
  exact MvPolynomial.isWeightedHomogeneous_zero K _ _

theorem mul {n m : ℤ} {u v : (w387038 K)[X]} (hu : w916944 a n u) (w573381 : w916944 a m v) :
    w916944 a (n + m) (u * v) := fun k => by
  rw [coeff_mul]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun x hx => ?_
  convert (hu x.1).mul (w573381 x.2) using 1
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
  push_cast
  ring

theorem v121055 {n : ℤ} {u v : (w387038 K)[X]} (hu : w916944 a n u) (w573381 : w916944 a n v) :
    w916944 a n (u - v) := fun i => by
  rw [coeff_sub]
  exact (hu i).sub (w573381 i)

theorem add {n : ℤ} {u v : (w387038 K)[X]} (hu : w916944 a n u) (w573381 : w916944 a n v) :
    w916944 a n (u + v) := fun i => by
  rw [coeff_add]
  exact (hu i).add (w573381 i)

theorem v235622 (j : ℕ) : w916944 a (a * (j : ℤ)) (X ^ j : (w387038 K)[X]) := fun i => by
  rw [coeff_X_pow]
  split_ifs with h
  · rw [h, sub_self]
    exact MvPolynomial.isWeightedHomogeneous_one K _
  · exact MvPolynomial.isWeightedHomogeneous_zero K _ _

private theorem w446159 {N : ℕ} {n : ℤ} {G u : (w387038 K)[X]} (hG : G.Monic)
    (hN : G.natDegree = N) (hw : w916944 a (a * (N : ℤ)) G) (hu : w916944 a n u) :
    ∃ f r : (w387038 K)[X], w916944 a (n - a * (N : ℤ)) f ∧ w916944 a n r ∧
      r.degree < G.degree ∧ r + G * f = u := by
  obtain ⟨k, hk⟩ : ∃ k, u.natDegree = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing u with
  | _ k ih =>
  by_cases hb : u.degree < G.degree
  · exact ⟨0, u, v665726 _, hu, hb, by simp⟩
  rw [not_lt] at hb
  have w624311 : N ≤ k := hN ▸ hk ▸ natDegree_le_natDegree hb
  have w736210 : G ≠ 0 := hG.ne_zero
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [degree_zero, le_bot_iff, degree_eq_bot] at hb
    exact w736210 hb
  have hlc : u.coeff k ≠ 0 := hk ▸ leadingCoeff_ne_zero.mpr hu0
  set c : (w387038 K)[X] := C (u.coeff k) * X ^ (k - N) with hc
  have w673740 : w916944 a (n - a * (N : ℤ)) c := fun i => by
    rw [hc, coeff_C_mul_X_pow]
    split_ifs with h
    · rw [h, show n - a * (N : ℤ) - a * ((k - N : ℕ) : ℤ) = n - a * k by
        rw [Nat.cast_sub w624311]; ring]
      exact hu k
    · exact MvPolynomial.isWeightedHomogeneous_zero K _ _
  have w220781 : w916944 a n (u - c * G) := hu.v121055 (by simpa using w673740.mul hw)
  by_cases hu' : u - c * G = 0
  · exact ⟨c, 0, w673740, v665726 _, by simpa [bot_lt_iff_ne_bot] using w736210,
      by linear_combination -hu'⟩
  have w795580 : (c * G).degree = u.degree := by
    rw [hG.degree_mul, hc, degree_C_mul_X_pow _ hlc, degree_eq_natDegree w736210,
      degree_eq_natDegree hu0, hN, hk, ← Nat.cast_add, Nat.sub_add_cancel w624311]
  have hlead : u.leadingCoeff = (c * G).leadingCoeff := by
    rw [leadingCoeff_mul_monic hG, hc, leadingCoeff_C_mul_X_pow, leadingCoeff, hk]
  have hlt : (u - c * G).natDegree < k :=
    hk ▸ natDegree_lt_natDegree hu' (degree_sub_lt_left w795580.symm hu0 hlead)
  obtain ⟨f, r, hf, hr, hrd, he⟩ := ih _ hlt w220781 rfl
  exact ⟨f + c, r, hf.add w673740, hr, hrd, by linear_combination he⟩

theorem v439107 {N : ℕ} {n : ℤ} {G u : (w387038 K)[X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : w916944 a (a * (N : ℤ)) G) (hu : w916944 a n u) : w916944 a n (u %ₘ G) := by
  obtain ⟨f, r, -, hr, hrd, he⟩ := w446159 hG hN hw hu
  rwa [(div_modByMonic_unique f r hG ⟨he, hrd⟩).2]

end w916944

theorem w858544.w547788 {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G) :
    w916944 a (a * (N : ℤ)) G := fun i => by
  by_cases hi : i ≤ N
  · have he : a * (N : ℤ) - a * (i : ℤ) = ((a * (N - i) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hi]
      ring
    rw [he, w040460]
    exact hG.hom i hi
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    exact MvPolynomial.isWeightedHomogeneous_zero K _ _

theorem w594378 {a N w : ℕ} {G H : (w387038 K)[X]} (hG : w042895 a N G)
    (hH : ∀ i, (H.coeff i).IsHomogeneous (w - a * i)) (w837062 : ∀ i, w < a * i → H.coeff i = 0) :
    (v163401 G H).IsHomogeneous (N * w) := by
  have w169195 : w916944 a (w : ℤ) H := fun i => by
    by_cases hi : a * i ≤ w
    · rw [← Nat.cast_mul, ← Nat.cast_sub hi, w040460]
      exact hH i
    · rw [w837062 i (by omega)]
      exact MvPolynomial.isWeightedHomogeneous_zero K _ _
  have hdim : (AdjoinRoot.powerBasis' hG.monic).dim = N := by
    rw [AdjoinRoot.powerBasis'_dim, hG.deg]
  rw [← w040460, v163401,
    Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hG.monic).basis, Matrix.det_apply']
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [← map_intCast (MvPolynomial.C : K →+* w387038 K)]
  refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ _
  have hsum : ∑ i, ((w : ℤ) + a * ((i : Fin (AdjoinRoot.powerBasis' hG.monic).dim) : ℕ) -
      a * ((σ i : Fin _) : ℕ)) = ((N * w : ℕ) : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Equiv.sum_comp σ (fun i : Fin (AdjoinRoot.powerBasis' hG.monic).dim => (a : ℤ) * (i : ℕ)),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim]
    push_cast
    ring
  rw [← hsum]
  refine MvPolynomial.IsWeightedHomogeneous.prod _ _ _ fun i _ => ?_
  rw [w513291]
  exact w916944.v439107 hG.monic hG.deg (w858544.w547788 hG)
    (w169195.mul (w916944.v235622 i)) (σ i)

end Weight

end w403962.w897473
