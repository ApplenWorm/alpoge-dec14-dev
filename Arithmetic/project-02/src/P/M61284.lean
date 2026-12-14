import P.M15797

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w541206.v228379

variable {L : Type} [Field L]

private def w831993 (a b : ℤ) (y : LaurentSeries L) : Prop :=
  ∀ n, y.coeff n ≠ 0 → a ≤ n ∧ n ≤ b

private theorem w322806 (a b : ℤ) : w831993 a b (0 : LaurentSeries L) := fun n hn => by
  simp at hn

private theorem w831993.add {a b : ℤ} {x y : LaurentSeries L} (hx : w831993 a b x)
    (hy : w831993 a b y) : w831993 a b (x + y) := by
  intro n hn
  rw [HahnSeries.coeff_add] at hn
  by_cases h : x.coeff n = 0
  · rw [h, zero_add] at hn
    exact hy n hn
  · exact hx n h

private theorem w831993.v480196 {a b : ℤ} {x : LaurentSeries L} (hx : w831993 a b x) :
    w831993 a b (-x) := by
  intro n hn
  rw [HahnSeries.coeff_neg, neg_ne_zero] at hn
  exact hx n hn

private theorem w831993.mul {a b c d : ℤ} {x y : LaurentSeries L} (hx : w831993 a b x)
    (hy : w831993 c d y) : w831993 (a + c) (b + d) (x * y) := by
  intro n hn
  obtain ⟨p, hp, q, hq, rfl⟩ := Set.mem_add.mp (HahnSeries.support_mul_subset hn)
  have h1 := hx p hp
  have h2 := hy q hq
  constructor <;> omega

private theorem w627454 {α : Type} (s : Finset α) (f : α → LaurentSeries L) {a b : ℤ}
    (h : ∀ i ∈ s, w831993 a b (f i)) : w831993 a b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w322806 a b
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem w241363 {α : Type} (s : Finset α) (f : α → LaurentSeries L) (a b : α → ℤ)
    (h : ∀ i ∈ s, w831993 (a i) (b i) (f i)) :
    w831993 (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro n hn
    rw [Finset.prod_empty, HahnSeries.coeff_one] at hn
    rw [Finset.sum_empty, Finset.sum_empty]
    split_ifs at hn with h0
    · omega
    · exact absurd rfl hn
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem w850123 {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (LaurentSeries L)) (w : ι → ℕ) (e : ℕ)
    (hA : ∀ i j, w831993 ((w j : ℤ) - w i - e) 0 (A i j)) (s : Finset ι) :
    w831993 (-((s.card : ℤ) * e)) 0 (A.submatrix (Subtype.val : s → ι) Subtype.val).det := by
  rw [Matrix.det_apply]
  refine w627454 _ _ fun σ _ => ?_
  have hp := w241363 Finset.univ
    (fun i : s => A.submatrix (Subtype.val : s → ι) Subtype.val (σ i) i)
    (fun i : s => (w (i : ι) : ℤ) - w (σ i : ι) - e) (fun _ => 0) fun i _ => hA _ _
  have hsum : ∑ i : s, ((w (i : ι) : ℤ) - w (σ i : ι) - e) = -((s.card : ℤ) * e) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Equiv.sum_comp σ (fun i : s => (w (i : ι) : ℤ))]
    simp
  rw [hsum, Finset.sum_const_zero] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> rw [hσ]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]
    exact hp.v480196

private theorem w461461 {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (LaurentSeries L)) (w : ι → ℕ) (e : ℕ)
    (hA : ∀ i j, w831993 ((w j : ℤ) - w i - e) 0 (A i j)) (k : ℕ) (hk : k ≤ Fintype.card ι) :
    w831993 (-((k : ℤ) * e)) 0 (A.charpoly.coeff (Fintype.card ι - k)) := by
  rw [Matrix.charpoly_coeff_eq_sum_minors A k hk]
  have hs : w831993 (-((k : ℤ) * e)) 0 (∑ s ∈ Finset.univ.powersetCard k,
      (A.submatrix (Subtype.val : s → ι) Subtype.val).det) := by
    refine w627454 _ _ fun s hs => ?_
    have := w850123 A w e hA s
    rwa [(Finset.mem_powersetCard.mp hs).2] at this
  rcases neg_one_pow_eq_or (LaurentSeries L) k with h | h <;> rw [h]
  · rwa [one_mul]
  · rw [neg_one_mul]
    exact hs.v480196

private theorem w831993.w745309 {a b : ℤ} {x : LaurentSeries L} (hx : w831993 a b x) (h0 : x ≠ 0) :
    a ≤ x.order ∧ x.order ≤ b :=
  hx _ (mt HahnSeries.coeff_order_eq_zero.mp h0)

theorem w227547 : v642739 := by
  intro L ι _ _ m w h e A hm hrel hA
  classical
  have w862596 : ∀ i j, w831993 ((w j : ℤ) - w i - e) 0 (A i j) := fun i j n hn => hA i j n hn
  have w557112 : (Matrix.scalar ι h - A).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨m, fun h0 => ?_, ?_⟩
    · obtain ⟨i, hi⟩ := hm
      exact hi (congrFun h0 i)
    · funext i
      rw [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero, Matrix.scalar_apply,
        Matrix.mulVec_diagonal, hrel i]
      rfl
  have heval : A.charpoly.eval h = 0 := by
    rw [Matrix.eval_charpoly]
    exact w557112
  by_cases hh : h = 0
  · rw [hh, HahnSeries.order_zero]
    positivity
  by_contra hlt
  push Not at hlt
  set N := Fintype.card ι
  set v := h.order with w573381
  set c := fun k => A.charpoly.coeff k
  have w795580 : A.charpoly.natDegree = N := Matrix.charpoly_natDegree_eq_dim A
  have w133564 : c N = 1 := by
    have := (Matrix.charpoly_monic A).coeff_natDegree
    rwa [w795580] at this
  have hbound : ∀ k ≤ N, c k ≠ 0 → -(((N - k : ℕ) : ℤ) * e) ≤ (c k).order ∧ (c k).order ≤ 0 :=
    fun k hk w960916 => by
      have := w461461 A w e w862596 (N - k) (Nat.sub_le _ _)
      rw [Nat.sub_sub_self hk] at this
      exact this.w745309 w960916
  have hex : ∃ k, c k ≠ 0 := ⟨N, by rw [w133564]; exact one_ne_zero⟩
  set j := Nat.find hex with hj
  have hcj : c j ≠ 0 := Nat.find_spec hex
  have w525050 : j ≤ N := Nat.find_min' hex (by rw [w133564]; exact one_ne_zero)
  have w220495 : c j * h ^ j ≠ 0 := mul_ne_zero hcj (pow_ne_zero _ hh)
  have w151207 : (c j * h ^ j).order = (c j).order + j * v := by
    rw [HahnSeries.order_mul hcj (pow_ne_zero _ hh), HahnSeries.order_pow, nsmul_eq_mul]
  have hsum : ∑ k ∈ Finset.range (N + 1), c k * h ^ k = 0 := by
    rw [← w795580, ← Polynomial.eval_eq_sum_range]
    exact heval
  have hcoeff := congrArg (fun y : LaurentSeries L => y.coeff (c j * h ^ j).order) hsum
  simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single j] at hcoeff
  · exact w220495 (HahnSeries.coeff_order_eq_zero.mp hcoeff)
  · intro k hk hkj
    have w844260 : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases lt_or_gt_of_ne hkj with hlt' | hgt
    · have : c k = 0 := by
        by_contra w713276
        exact Nat.find_min hex hlt' w713276
      rw [this, zero_mul, HahnSeries.coeff_zero]
    · by_cases w960916 : c k = 0
      · rw [w960916, zero_mul, HahnSeries.coeff_zero]
      apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [HahnSeries.order_mul w960916 (pow_ne_zero _ hh), HahnSeries.order_pow, nsmul_eq_mul, w151207]
      have h1 := (hbound k w844260 w960916).1
      have h2 := (hbound j w525050 hcj).2
      have w961853 : (N : ℤ) * e < v := by exact_mod_cast hlt
      have he : (0 : ℤ) ≤ e := by positivity
      have hkj' : (j : ℤ) + 1 ≤ k := by exact_mod_cast hgt
      have w624311 : ((N - k : ℕ) : ℤ) = N - k := by push_cast [w844260]; ring
      rw [w624311] at h1
      have hv1 : ((j : ℤ) + 1) * v ≤ k * v :=
        mul_le_mul_of_nonneg_right hkj' (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) N) he])
      have w759457 : (0 : ℤ) ≤ k * e := by positivity
      rw [← w573381]
      linarith
  · intro hj'
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le w525050)) hj'

end w439130.w705092.w541206.v228379
