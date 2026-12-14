import P.M21349

noncomputable section
namespace w403962.w897473
open Polynomial

namespace w476273
variable {K : Type} [Field K] {a : ℕ}

theorem v665726 (n : ℤ) : w476273 a n (0 : K[X][X]) := by
  intro i h
  simp at h

theorem mul {n m : ℤ} {u v : K[X][X]} (hu : w476273 a n u) (w573381 : w476273 a m v) :
    w476273 a (n + m) (u * v) := by
  intro k hk
  rw [coeff_mul] at hk ⊢
  have key : ∀ y ∈ Finset.HasAntidiagonal.antidiagonal k, u.coeff y.1 * v.coeff y.2 ≠ 0 →
      ((u.coeff y.1 * v.coeff y.2).natDegree + a * k : ℤ) ≤ n + m := by
    intro y hy hy0
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
    have h1 := hu y.1 (left_ne_zero_of_mul hy0)
    have h2 := w573381 y.2 (right_ne_zero_of_mul hy0)
    have h3 : ((u.coeff y.1 * v.coeff y.2).natDegree : ℤ) ≤
        (u.coeff y.1).natDegree + (v.coeff y.2).natDegree := by exact_mod_cast natDegree_mul_le
    rw [← hy]
    push_cast
    linarith
  obtain ⟨x, hx, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have hB : ((n + m - a * k).toNat : ℤ) = n + m - a * k :=
    Int.toNat_of_nonneg
      (by linarith [key x hx hx0, Int.natCast_nonneg (u.coeff x.1 * v.coeff x.2).natDegree])
  have hle := natDegree_sum_le_of_forall_le (Finset.HasAntidiagonal.antidiagonal k)
    (fun y ↦ u.coeff y.1 * v.coeff y.2) (n := (n + m - a * k).toNat) fun y hy ↦ by
      by_cases hy0 : u.coeff y.1 * v.coeff y.2 = 0
      · simp [hy0]
      · have := key y hy hy0
        zify
        linarith
  zify at hle
  linarith

theorem add {n : ℤ} {u v : K[X][X]} (hu : w476273 a n u) (w573381 : w476273 a n v) :
    w476273 a n (u + v) := by
  intro i hi
  rw [coeff_add] at hi ⊢
  by_cases h1 : u.coeff i = 0
  · rw [h1, zero_add] at hi ⊢
    exact w573381 i hi
  by_cases h2 : v.coeff i = 0
  · rw [h2, add_zero] at hi ⊢
    exact hu i hi
  have h := natDegree_add_le (u.coeff i) (v.coeff i)
  rw [max_def] at h
  split_ifs at h <;> zify at h <;> linarith [hu i h1, w573381 i h2]

theorem v480196 {n : ℤ} {u : K[X][X]} (hu : w476273 a n u) : w476273 a n (-u) := by
  intro i hi
  rw [coeff_neg, neg_ne_zero] at hi
  rw [coeff_neg, natDegree_neg]
  exact hu i hi

theorem v121055 {n : ℤ} {u v : K[X][X]} (hu : w476273 a n u) (w573381 : w476273 a n v) :
    w476273 a n (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add w573381.v480196

theorem mono {n m : ℤ} {u : K[X][X]} (h : n ≤ m) (hu : w476273 a n u) : w476273 a m u :=
  fun i hi ↦ (hu i hi).trans h

private theorem w938222 (u : K[X][X]) (i : ℕ) :
    (w950630 u).coeff i = derivative (u.coeff i) := by
  rw [w950630, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

theorem w395097 {n : ℤ} {u : K[X][X]} (hu : w476273 a n u) :
    w476273 a (n - 1) (w950630 u) := by
  intro i hi
  rw [w938222] at hi ⊢
  have hd : (u.coeff i).natDegree ≠ 0 := fun hd ↦ hi (derivative_of_natDegree_zero hd)
  have h1 := hu i fun h ↦ hi (by rw [h, derivative_zero])
  have h2 := natDegree_derivative_lt hd
  zify at h2
  linarith

theorem w264976 {n : ℤ} {u : K[X][X]} (hu : w476273 a n u) :
    w476273 a (n - a) (derivative u) := by
  intro i hi
  rw [coeff_derivative] at hi ⊢
  have h1 := hu (i + 1) (left_ne_zero_of_mul hi)
  have h2 : (u.coeff (i + 1) * (i + 1)).natDegree ≤ (u.coeff (i + 1)).natDegree :=
    natDegree_mul_le.trans (by rw [← Nat.cast_succ, natDegree_natCast, add_zero])
  zify at h2
  push_cast at h1
  linarith

theorem w026871 {n : ℤ} {h : K[X]} {u : K[X][X]} (hh : h ≠ 0) :
    w476273 a (n + h.natDegree) (C h * u) ↔ w476273 a n u := by
  refine forall_congr' fun i ↦ ?_
  rw [coeff_C_mul, mul_ne_zero_iff, and_iff_right hh]
  refine imp_congr_right fun hi ↦ ?_
  rw [natDegree_mul hh hi]
  push_cast
  constructor <;> intro <;> linarith

theorem w795537 (j e : ℕ) : w476273 a (j + a * e : ℕ) (C (X ^ j) * X ^ e : K[X][X]) := by
  intro i hi
  rw [coeff_C_mul_X_pow] at hi ⊢
  split_ifs at hi ⊢ with h
  · subst h
    simp
  · exact absurd rfl hi

private theorem w446159 {N : ℕ} {G : K[X][X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : w476273 a (a * N) G) (k : ℕ) :
    ∀ (n : ℤ) (u : K[X][X]), u.natDegree = k → w476273 a n u →
      ∃ f r : K[X][X], w476273 a (n - a * N) f ∧ w476273 a n r ∧ r.degree < G.degree ∧
        r + G * f = u := by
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
    exact w736210 (degree_eq_bot.mp (le_bot_iff.mp (degree_zero (R := K[X]) ▸ hb)))
  have hlc : u.coeff k ≠ 0 := hk ▸ leadingCoeff_ne_zero.mpr hu0
  set w : K[X][X] := C (u.coeff k) * X ^ (k - N) with w381514
  have w293587 : w476273 a (n - a * N) w := by
    intro i hi
    rw [w381514, coeff_C_mul_X_pow] at hi ⊢
    split_ifs at hi ⊢ with h
    · subst h
      have := hu k hlc
      rw [Nat.cast_sub w624311]
      linarith
    · exact absurd rfl hi
  have w176892 : w476273 a n (u - w * G) := hu.v121055 (by simpa using w293587.mul hw)
  by_cases hu' : u - w * G = 0
  · refine ⟨w, 0, w293587, v665726 _, ?_, ?_⟩
    · rw [degree_zero, bot_lt_iff_ne_bot, Ne, degree_eq_bot]
      exact w736210
    · linear_combination (-1 : K[X][X]) * hu'
  have w795580 : (w * G).degree = u.degree := by
    rw [hG.degree_mul, w381514, degree_C_mul_X_pow _ hlc, degree_eq_natDegree w736210,
      degree_eq_natDegree hu0, hN, hk, ← Nat.cast_add, Nat.sub_add_cancel w624311]
  have hlead : u.leadingCoeff = (w * G).leadingCoeff := by
    rw [leadingCoeff_mul_monic hG, w381514, leadingCoeff_C_mul_X_pow, leadingCoeff, hk]
  have hlt : (u - w * G).degree < u.degree := degree_sub_lt_left w795580.symm hu0 hlead
  obtain ⟨f, r, hf, hr, hrd, he⟩ :=
    ih _ (hk ▸ natDegree_lt_natDegree hu' hlt) n (u - w * G) rfl w176892
  exact ⟨f + w, r, hf.add w293587, hr, hrd, by linear_combination he⟩

theorem w925325 {N : ℕ} {n : ℤ} {G u : K[X][X]} (hG : G.Monic)
    (hN : G.natDegree = N) (hw : w476273 a (a * N) G) (hu : w476273 a n u) :
    w476273 a n (u %ₘ G) ∧ w476273 a (n - a * N) (u /ₘ G) := by
  obtain ⟨f, r, hf, hr, hrd, he⟩ := w446159 hG hN hw _ n u rfl hu
  obtain ⟨hq, hm⟩ := div_modByMonic_unique f r hG ⟨he, hrd⟩
  rw [hq, hm]
  exact ⟨hr, hf⟩

end w476273

theorem w863053 : w399559 := fun _ _ _ ↦
  ⟨fun _ _ _ _ ↦ w476273.mul, fun _ _ _ hu w573381 ↦ ⟨hu.add w573381, hu.v121055 w573381⟩,
    fun _ _ _ h hu ↦ hu.mono h, fun _ _ hu ↦ hu.w395097, fun _ _ hu ↦ hu.w264976,
    fun _ _ _ _ hG hN hw hu ↦ w476273.w925325 hG hN hw hu,
    fun _ _ _ hh ↦ w476273.w026871 hh, fun j e ↦ w476273.w795537 j e⟩

end w403962.w897473
