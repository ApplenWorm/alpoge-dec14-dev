import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace w439130.v274497.w279831
open MvPolynomial

private lemma w859170 {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) (hf : ∀ i, 1 ≤ f i) (j : ι) :
    f j ≤ ∏ i, f i := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)]
  have h1 : 1 ≤ ∏ i ∈ Finset.univ.erase j, f i := Finset.one_le_prod₀ (fun i _ => hf i)
  nlinarith [hf j]

private lemma w323155 {K : Type} [Field K] (v : AbsoluteValue K ℝ) {d e : ℕ} (y : Fin d → K) (B : ℝ)
    (hB1 : 1 ≤ B) (hB : ∀ l, max (v (y l)) 1 ≤ B) (m : Fin d →₀ ℕ) (hm : ∑ i, m i ≤ e) :
    v (∏ i, y i ^ m i) ≤ B ^ e := by
  rw [map_prod]
  simp_rw [map_pow]
  calc ∏ i, v (y i) ^ m i ≤ ∏ i, B ^ m i :=
        Finset.prod_le_prod₀ (fun i _ => by positivity)
          (fun i _ => pow_le_pow_left₀ (v.nonneg _) ((le_max_left _ _).trans (hB i)) _)
    _ = B ^ ∑ i, m i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ B ^ e := pow_le_pow_right₀ hB1 hm

private lemma w890767 {d e : ℕ} {P : MvPolynomial (Fin d) ℤ} (hP : P.totalDegree ≤ e)
    {m : Fin d →₀ ℕ} (hm : m ∈ P.support) : ∑ i, m i ≤ e := by
  have h := le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact h.trans hP

private lemma w799126 {K : Type} [Field K] (v : AbsoluteValue K ℝ) (z : ℤ) :
    v (z : K) ≤ (z.natAbs : ℝ) := by
  rw [← v.apply_natAbs_eq]
  exact v.apply_nat_le_self _

theorem w300005 {K : Type} [Field K] (v : AbsoluteValue K ℝ) {d e : ℕ} (P : MvPolynomial (Fin d) ℤ)
    (hP : P.totalDegree ≤ e) (y : Fin d → K) (B : ℝ) (hB1 : 1 ≤ B) (hB : ∀ l, max (v (y l)) 1 ≤ B) :
    max (v (aeval y P)) 1 ≤ max (∑ m ∈ P.support, ((P.coeff m).natAbs : ℝ)) 1 * B ^ e := by
  have hBe : 1 ≤ B ^ e := one_le_pow₀ hB1
  have h : v (aeval y P) ≤ (∑ m ∈ P.support, ((P.coeff m).natAbs : ℝ)) * B ^ e := by
    rw [aeval_def, eval₂_eq', Finset.sum_mul]
    refine (v.sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    rw [map_mul, eq_intCast]
    exact mul_le_mul (w799126 v _) (w323155 v y B hB1 hB m (w890767 hP hm))
      (v.nonneg _) (Nat.cast_nonneg _)
  refine max_le (h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) ?_
  exact one_le_mul_of_one_le_of_one_le (le_max_right _ _) hBe

theorem w379054 {K : Type} [Field K] {v : AbsoluteValue K ℝ} (w573381 : IsNonarchimedean v)
    {d e : ℕ} (P : MvPolynomial (Fin d) ℤ) (hP : P.totalDegree ≤ e) (y : Fin d → K) (B : ℝ) (hB1 : 1 ≤ B)
    (hB : ∀ l, max (v (y l)) 1 ≤ B) :
    max (v (aeval y P)) 1 ≤ B ^ e := by
  have hBe : 1 ≤ B ^ e := one_le_pow₀ hB1
  refine max_le ?_ hBe
  rw [aeval_def, eval₂_eq']
  rcases P.support.eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty, map_zero]
    linarith
  obtain ⟨m, hm, hle⟩ := IsNonarchimedean.finset_image_add_of_nonempty (hna := w573381)
    (g := fun m => algebraMap ℤ K (P.coeff m) * ∏ i, y i ^ m i) h
  refine hle.trans ?_
  rw [map_mul, eq_intCast]
  have hc : v ((P.coeff m : ℤ) : K) ≤ 1 := w573381.apply_intCast_le_one (map_zero_le v 1) (map_one v)
    (fun a => map_neg_eq_map v a)
  have w295639 := w323155 v y B hB1 hB m (w890767 hP hm)
  calc v ((P.coeff m : ℤ) : K) * v (∏ i, y i ^ m i) ≤ 1 * B ^ e :=
        mul_le_mul hc w295639 (v.nonneg _) zero_le_one
    _ = B ^ e := one_mul _

theorem w388125 {K : Type} [Field K] (v : AbsoluteValue K ℝ) {d : ℕ} (hd : 0 < d) (a : Fin d → K) (x : K)
    (hx : x ^ d + ∑ l, a l * x ^ (l : ℕ) = 0) :
    max (v x) 1 ≤ d * ∏ l, max (v (a l)) 1 := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hA1 : 1 ≤ ∏ l, max (v (a l)) 1 := Finset.one_le_prod₀ (fun l _ => le_max_right _ _)
  have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  rcases le_or_gt (v x) 1 with hx1 | hx1
  · rw [max_eq_right hx1]
    exact one_le_mul_of_one_le_of_one_le hn hA1
  rw [max_eq_left hx1.le]
  have hxd : x ^ (n + 1) = -∑ l, a l * x ^ (l : ℕ) := eq_neg_of_add_eq_zero_left hx
  have hS : v x * v x ^ n ≤ (∑ l, v (a l)) * v x ^ n := by
    rw [← pow_succ', ← map_pow, hxd, map_neg_eq_map, Finset.sum_mul]
    refine (v.sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [map_mul, map_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1.le (Nat.lt_succ_iff.mp l.is_lt)) (v.nonneg _)
  have hxS : v x ≤ ∑ l, v (a l) := le_of_mul_le_mul_right hS (pow_pos (by linarith) n)
  calc v x ≤ ∑ l, v (a l) := hxS
    _ ≤ ∑ _l : Fin (n + 1), ∏ l, max (v (a l)) 1 := Finset.sum_le_sum fun l _ =>
        (le_max_left _ _).trans (w859170 (fun l => max (v (a l)) 1) (fun _ => le_max_right _ _) l)
    _ = ((n + 1 : ℕ) : ℝ) * ∏ l, max (v (a l)) 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem w029022 {K : Type} [Field K] {v : AbsoluteValue K ℝ} (w573381 : IsNonarchimedean v)
    {d : ℕ} (a : Fin d → K) (x : K) (hx : x ^ d + ∑ l, a l * x ^ (l : ℕ) = 0) :
    max (v x) 1 ≤ ∏ l, max (v (a l)) 1 := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp at hx
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hA1 : 1 ≤ ∏ l, max (v (a l)) 1 := Finset.one_le_prod₀ (fun l _ => le_max_right _ _)
  rcases le_or_gt (v x) 1 with hx1 | hx1
  · rw [max_eq_right hx1]
    exact hA1
  rw [max_eq_left hx1.le]
  have hxd : x ^ (n + 1) = -∑ l, a l * x ^ (l : ℕ) := eq_neg_of_add_eq_zero_left hx
  obtain ⟨l, -, hle⟩ := IsNonarchimedean.finset_image_add_of_nonempty (hna := w573381)
    (g := fun l : Fin (n + 1) => a l * x ^ (l : ℕ)) Finset.univ_nonempty
  have hS : v x * v x ^ n ≤ v (a l) * v x ^ n := by
    rw [← pow_succ', ← map_pow, hxd, map_neg_eq_map]
    refine hle.trans ?_
    rw [map_mul, map_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1.le (Nat.lt_succ_iff.mp l.is_lt)) (v.nonneg _)
  have hxa : v x ≤ v (a l) := le_of_mul_le_mul_right hS (pow_pos (by linarith) n)
  exact hxa.trans ((le_max_left _ _).trans
    (w859170 (fun l => max (v (a l)) 1) (fun _ => le_max_right _ _) l))

end w439130.v274497.w279831
