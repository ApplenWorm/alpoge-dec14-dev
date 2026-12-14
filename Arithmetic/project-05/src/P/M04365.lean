import Mathlib
import P.M40876
import P.M33800

noncomputable section
namespace w439130.D
open Polynomial

section Weight
variable {K : Type} [Field K]

theorem w040460 {σ : Type} (p : MvPolynomial σ K) (n : ℕ) :
    p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n : ℤ) ↔ p.IsHomogeneous n := by
  have hw : ∀ d : σ →₀ ℕ, Finsupp.weight (fun _ => (1 : ℤ)) d = (Finsupp.weight (1 : σ → ℕ) d : ℤ) := by
    intro d
    simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  constructor
  · intro h d hd
    exact_mod_cast (hw d).symm.trans (h hd)
  · intro h d hd
    rw [hw, h hd]

def w916944 (a : ℕ) (n : ℤ) (u : (w387038 K)[X]) : Prop :=
  ∀ i : ℕ, (u.coeff i).IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n - a * i)

namespace w916944
variable {a : ℕ}

private theorem v674953 (m : ℤ) (p : w387038 K) :
    p ∈ MvPolynomial.weightedHomogeneousSubmodule K (fun _ => (1 : ℤ)) m ↔
      p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) m :=
  MvPolynomial.mem_weightedHomogeneousSubmodule K _ m p

theorem v665726 (n : ℤ) : w916944 a n (0 : (w387038 K)[X]) := by
  intro i d hd
  simp at hd

theorem mul {n m : ℤ} {u v : (w387038 K)[X]} (hu : w916944 a n u) (w573381 : w916944 a m v) :
    w916944 a (n + m) (u * v) := by
  intro k
  rw [coeff_mul, ← v674953]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hxk : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have he : n + m - a * (k : ℤ) = (n - a * (x.1 : ℤ)) + (m - a * (x.2 : ℤ)) := by
    rw [← hxk]; push_cast; ring
  rw [v674953, he]
  exact (hu x.1).mul (w573381 x.2)

theorem v121055 {n : ℤ} {u v : (w387038 K)[X]} (hu : w916944 a n u) (w573381 : w916944 a n v) :
    w916944 a n (u - v) := by
  intro i
  rw [coeff_sub, ← v674953]
  exact Submodule.sub_mem _ ((v674953 _ _).2 (hu i)) ((v674953 _ _).2 (w573381 i))

theorem add {n : ℤ} {u v : (w387038 K)[X]} (hu : w916944 a n u) (w573381 : w916944 a n v) :
    w916944 a n (u + v) := by
  intro i
  rw [coeff_add, ← v674953]
  exact Submodule.add_mem _ ((v674953 _ _).2 (hu i)) ((v674953 _ _).2 (w573381 i))

theorem v235622 (j : ℕ) : w916944 a (a * (j : ℤ)) (X ^ j : (w387038 K)[X]) := by
  intro i
  rw [coeff_X_pow]
  split_ifs with h
  · subst h
    rw [sub_self]
    simpa using MvPolynomial.isWeightedHomogeneous_C (fun _ : Fin 2 => (1 : ℤ)) (1 : K)
  · intro d hd
    simp at hd

theorem w446159 {N : ℕ} {G : (w387038 K)[X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : w916944 a (a * (N : ℤ)) G) :
    ∀ (k : ℕ) (n : ℤ) (u : (w387038 K)[X]), u.natDegree = k → w916944 a n u →
      ∃ f r : (w387038 K)[X], w916944 a (n - a * (N : ℤ)) f ∧ w916944 a n r ∧ r.degree < G.degree ∧
        r + G * f = u := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n u hk hu
  by_cases hb : u.degree < G.degree
  · exact ⟨0, u, v665726 _, hu, hb, by simp⟩
  rw [not_lt] at hb
  have w624311 : N ≤ k := hN ▸ hk ▸ natDegree_le_natDegree hb
  have w736210 : G ≠ 0 := hG.ne_zero
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [degree_zero, le_bot_iff, degree_eq_bot] at hb
    exact w736210 hb
  have hlc : u.coeff k ≠ 0 := by
    rw [← hk]; exact leadingCoeff_ne_zero.mpr hu0
  set c : (w387038 K)[X] := C (u.coeff k) * X ^ (k - N) with w839225
  have w673740 : w916944 a (n - a * (N : ℤ)) c := by
    intro i
    rw [w839225, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h
      have he : n - a * (N : ℤ) - a * ((k - N : ℕ) : ℤ) = n - a * (k : ℤ) := by
        rw [Nat.cast_sub w624311]; ring
      rw [he]
      exact hu k
    · intro d hd
      simp at hd
  have w344235 : w916944 a n (c * G) := by
    have := mul w673740 hw
    rwa [sub_add_cancel] at this
  have w176892 : w916944 a n (u - c * G) := v121055 hu w344235
  by_cases hu' : u - c * G = 0
  · refine ⟨c, 0, w673740, v665726 _, ?_, ?_⟩
    · rw [degree_zero, bot_lt_iff_ne_bot, Ne, degree_eq_bot]; exact w736210
    · linear_combination (-1 : (w387038 K)[X]) * hu'
  have w795580 : (c * G).degree = u.degree := by
    rw [hG.degree_mul, w839225, degree_C_mul_X_pow _ hlc, degree_eq_natDegree w736210,
      degree_eq_natDegree hu0, hN, hk, ← Nat.cast_add, Nat.sub_add_cancel w624311]
  have hlead : u.leadingCoeff = (c * G).leadingCoeff := by
    rw [leadingCoeff_mul_monic hG, w839225, leadingCoeff_C_mul_X_pow, leadingCoeff, hk]
  have hlt : (u - c * G).degree < u.degree := degree_sub_lt_left w795580.symm hu0 hlead
  have w083233 : (u - c * G).natDegree < k := hk ▸ natDegree_lt_natDegree hu' hlt
  obtain ⟨f, r, hf, hr, hrd, he⟩ := ih _ w083233 n (u - c * G) rfl w176892
  refine ⟨f + c, r, add hf w673740, hr, hrd, ?_⟩
  linear_combination he

theorem v439107 {N : ℕ} {n : ℤ} {G u : (w387038 K)[X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : w916944 a (a * (N : ℤ)) G) (hu : w916944 a n u) : w916944 a n (u %ₘ G) := by
  obtain ⟨f, r, -, hr, hrd, he⟩ := w446159 hG hN hw _ n u rfl hu
  rw [(div_modByMonic_unique f r hG ⟨he, hrd⟩).2]
  exact hr

end w916944

theorem w042895.w547788 {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G) : w916944 a (a * (N : ℤ)) G := by
  intro i
  by_cases hi : i ≤ N
  · have he : a * (N : ℤ) - a * (i : ℤ) = ((a * (N - i) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub hi]; ring
    rw [he, w040460]
    exact hG.hom i hi
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    intro d hd
    simp at hd

theorem w125007 {K : Type} [Field K] {a N w : ℕ} {G H : (w387038 K)[X]} (hG : w042895 a N G)
    (hH : ∀ i, (H.coeff i).IsHomogeneous (w - a * i)) (w837062 : ∀ i, w < a * i → H.coeff i = 0) :
    (v163401 G H).IsHomogeneous (N * w) := by
  have w169195 : w916944 a (w : ℤ) H := by
    intro i
    by_cases hi : a * i ≤ w
    · have he : (w : ℤ) - a * (i : ℤ) = ((w - a * i : ℕ) : ℤ) := by
        rw [Nat.cast_sub hi, Nat.cast_mul]
      rw [he, w040460]
      exact hH i
    · rw [w837062 i (by omega)]
      intro d hd
      simp at hd
  have w089497 := hG.w547788
  set b := (AdjoinRoot.powerBasis' hG.monic).basis with hb
  have hdim : (AdjoinRoot.powerBasis' hG.monic).dim = N := by
    rw [AdjoinRoot.powerBasis'_dim, hG.deg]
  have hentry : ∀ i j : Fin (AdjoinRoot.powerBasis' hG.monic).dim,
      (Algebra.leftMulMatrix b (AdjoinRoot.mk G H) i j).IsWeightedHomogeneous (fun _ => (1 : ℤ))
        ((w : ℤ) + a * (j : ℕ) - a * (i : ℕ)) := by
    intro i j
    rw [hb, w513291]
    exact (w916944.v439107 hG.monic hG.deg w089497 (w169195.mul (w916944.v235622 (j : ℕ)))) i
  rw [← w040460, v163401, Algebra.norm_eq_matrix_det b, Matrix.det_apply',
    ← w916944.v674953]
  refine Submodule.sum_mem _ fun σ _ => ?_
  rw [w916944.v674953, ← zero_add ((N * w : ℕ) : ℤ)]
  refine MvPolynomial.IsWeightedHomogeneous.mul ?_ ?_
  · rw [← map_intCast (MvPolynomial.C : K →+* w387038 K)]
    exact MvPolynomial.isWeightedHomogeneous_C _ _
  · have hsum : ∑ i, ((w : ℤ) + a * ((i : Fin (AdjoinRoot.powerBasis' hG.monic).dim) : ℕ) - a * ((σ i : Fin _) : ℕ))
        = ((N * w : ℕ) : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Equiv.sum_comp σ (fun i : Fin (AdjoinRoot.powerBasis' hG.monic).dim => (a : ℤ) * ((i : ℕ) : ℤ)),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim]
      push_cast; ring
    rw [← hsum]
    exact MvPolynomial.IsWeightedHomogeneous.prod _ _ _ fun i _ => hentry (σ i) i

end Weight

end w439130.D
