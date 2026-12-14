import Mathlib

noncomputable section

open PowerSeries Finset

namespace w439130.w705092.w541206.v228379.w031966

variable {R : Type} [CommRing R] (ν : RingSeminorm R) {r : ℝ}

def w604323 (r : ℝ) (N : ℕ) (q : PowerSeries R) : ℝ :=
  ∑ k ∈ range (N + 1), ν (coeff k q) * r ^ k

private theorem w805988 {ι : Type} (s : Finset ι) (f : ι → R) : ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (map_add_le_add ν _ _).trans (add_le_add le_rfl ih)

theorem w529091 (hr : 0 ≤ r) (N : ℕ) (q : PowerSeries R) : 0 ≤ w604323 ν r N q :=
  sum_nonneg fun k _ => mul_nonneg (apply_nonneg ν _) (pow_nonneg hr k)

theorem w013537 (hr : 0 ≤ r) {N k : ℕ} (hk : k ≤ N) (q : PowerSeries R) :
    ν (coeff k q) * r ^ k ≤ w604323 ν r N q :=
  single_le_sum (f := fun k => ν (coeff k q) * r ^ k) (fun k _ => mul_nonneg (apply_nonneg ν _) (pow_nonneg hr k))
    (mem_range.mpr (by omega))

theorem w479074 (hr : 0 ≤ r) {N N' : ℕ} (h : N ≤ N') (q : PowerSeries R) :
    w604323 ν r N q ≤ w604323 ν r N' q :=
  sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.mpr (by have := mem_range.mp hx; omega))
    fun k _ _ => mul_nonneg (apply_nonneg ν _) (pow_nonneg hr k)

theorem w988222 (hr : 0 ≤ r) (N : ℕ) (p q : PowerSeries R) :
    w604323 ν r N (p + q) ≤ w604323 ν r N p + w604323 ν r N q := by
  unfold w604323
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (map_add_le_add ν _ _) (pow_nonneg hr k)

theorem w075407 (N : ℕ) (q : PowerSeries R) : w604323 ν r N (-q) = w604323 ν r N q := by
  unfold w604323
  simp only [map_neg, map_neg_eq_map]

theorem w028618 (hr : 0 ≤ r) (N : ℕ) (p q : PowerSeries R) :
    w604323 ν r N (p - q) ≤ w604323 ν r N p + w604323 ν r N q := by
  rw [sub_eq_add_neg, ← w075407 ν (q := q)]
  exact w988222 ν hr N p (-q)

theorem w713995 (hr : 0 ≤ r) (N : ℕ) (c : R) (q : PowerSeries R) :
    w604323 ν r N (C c * q) ≤ ν c * w604323 ν r N q := by
  unfold w604323
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [coeff_C_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (map_mul_le_mul ν _ _) (pow_nonneg hr k)

theorem w098995 (hr : 0 ≤ r) (N : ℕ) {ι : Type} (s : Finset ι) (p : ι → PowerSeries R) :
    w604323 ν r N (∑ i ∈ s, p i) ≤ ∑ i ∈ s, w604323 ν r N (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w604323]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (w988222 ν hr N _ _).trans (add_le_add le_rfl ih)

theorem w632746 (hν : ν 1 ≤ 1) (N : ℕ) : w604323 ν r N 1 ≤ 1 := by
  unfold w604323
  rw [sum_range_succ']
  simp only [coeff_one, pow_zero, mul_one, ite_true]
  rw [sum_eq_zero fun k _ => by simp]
  simpa using hν

theorem w935129 (N : ℕ) (q : PowerSeries R) :
    w604323 ν r (N + 1) (X * q) = r * w604323 ν r N q := by
  unfold w604323
  rw [sum_range_succ', mul_sum]
  simp only [coeff_succ_X_mul, coeff_zero_X_mul, map_zero, zero_mul, add_zero, pow_succ]
  exact sum_congr rfl fun k _ => by ring

private theorem w620432 (q : PowerSeries R) : w604323 ν r 0 (X * q) = 0 := by
  simp [w604323, coeff_zero_X_mul]

theorem w127633 (hr : 0 ≤ r) (N : ℕ) (q : PowerSeries R) :
    w604323 ν r N (X * q) ≤ r * w604323 ν r N q := by
  cases N with
  | zero => rw [w620432]; exact mul_nonneg hr (w529091 ν hr _ _)
  | succ N =>
    rw [w935129]
    exact mul_le_mul_of_nonneg_left (w479074 ν hr (by omega) q) hr

theorem w532078 (hr : 0 ≤ r) (N j : ℕ) (q : PowerSeries R) :
    w604323 ν r N (X ^ j * q) ≤ r ^ j * w604323 ν r N q := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    exact (w127633 ν hr N _).trans (mul_le_mul_of_nonneg_left ih hr)

theorem w584756 (hr : 0 ≤ r) (N : ℕ) {j : ℕ} (hj : 1 ≤ j) (q : PowerSeries R) :
    w604323 ν r (N + 1) (X ^ j * q) ≤ r ^ j * w604323 ν r N q := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [pow_succ', mul_assoc, w935129, pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left (w532078 ν hr N i q) hr

theorem w038792 (hr : 0 ≤ r) (N : ℕ) (p q : PowerSeries R) :
    w604323 ν r N (p * q) ≤ w604323 ν r N p * w604323 ν r N q := by
  unfold w604323
  rw [sum_mul_sum]
  set g : ℕ → ℕ → ℝ := fun i j => (ν (coeff i p) * r ^ i) * (ν (coeff j q) * r ^ j) with hg
  have hg0 : ∀ i j, 0 ≤ g i j := fun i j =>
    mul_nonneg (mul_nonneg (apply_nonneg ν _) (pow_nonneg hr i)) (mul_nonneg (apply_nonneg ν _) (pow_nonneg hr j))
  calc ∑ k ∈ range (N + 1), ν (coeff k (p * q)) * r ^ k
      ≤ ∑ k ∈ range (N + 1), ∑ i ∈ range (k + 1), g i (k - i) := by
        refine sum_le_sum fun k _ => ?_
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine (mul_le_mul_of_nonneg_right (w805988 ν _ _) (pow_nonneg hr k)).trans ?_
        rw [sum_mul]
        refine sum_le_sum fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [hg, show r ^ k = r ^ i * r ^ (k - i) by rw [← pow_add]; congr 1; omega]
        calc ν (coeff i p * coeff (k - i) q) * (r ^ i * r ^ (k - i))
            ≤ ν (coeff i p) * ν (coeff (k - i) q) * (r ^ i * r ^ (k - i)) :=
              mul_le_mul_of_nonneg_right (map_mul_le_mul ν _ _) (mul_nonneg (pow_nonneg hr _) (pow_nonneg hr _))
          _ = ν (coeff i p) * r ^ i * (ν (coeff (k - i) q) * r ^ (k - i)) := by ring
    _ = ∑ i ∈ range (N + 1), ∑ k ∈ Ico i (N + 1), g i (k - i) := by
        simp only [range_eq_Ico]
        exact (sum_Ico_Ico_comm 0 (N + 1) fun i k => g i (k - i)).symm
    _ ≤ ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1), g i j := by
        refine sum_le_sum fun i hi => ?_
        rw [sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel_left]
        exact sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.mpr (by have := mem_range.mp hx; omega))
          fun j _ _ => hg0 i j

theorem w976897 (hr : 0 ≤ r) (N : ℕ) {p : PowerSeries R} (hp : constantCoeff p = 0)
    (q : PowerSeries R) :
    w604323 ν r (N + 1) (p * q) ≤ w604323 ν r (N + 1) p * w604323 ν r N q := by
  obtain ⟨p', rfl⟩ := X_dvd_iff.mpr hp
  rw [mul_assoc, w935129, w935129, mul_assoc]
  exact mul_le_mul_of_nonneg_left (w038792 ν hr N p' q) hr

theorem w641173 (hν : ν 1 ≤ 1) (hr : 0 ≤ r) (N n : ℕ) (p : PowerSeries R) :
    w604323 ν r N (p ^ n) ≤ w604323 ν r N p ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact w632746 ν hν N
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (w038792 ν hr N _ _).trans (mul_le_mul_of_nonneg_right ih (w529091 ν hr N p))

theorem w096327 {N : ℕ} {p q : PowerSeries R} (h : ∀ k ≤ N, coeff k p = coeff k q) :
    w604323 ν r N p = w604323 ν r N q :=
  sum_congr rfl fun k hk => by rw [h k (Nat.lt_succ_iff.mp (mem_range.mp hk))]

private theorem w192311 (hν : ν 1 ≤ 1) (hr : 0 ≤ r) {W V : PowerSeries R} (hWV : W * V = 1)
    (w537358 : constantCoeff W = 1) (hW : ∀ N, w604323 ν r N (W - 1) ≤ 1 / 2) (N : ℕ) :
    w604323 ν r N V ≤ 2 := by
  have hV : V = 1 - (W - 1) * V := by rw [sub_mul, hWV, one_mul]; ring
  have h0 : constantCoeff (W - 1) = 0 := by simp [w537358]
  induction N with
  | zero =>
    have hc : coeff 0 V = 1 := by
      have := congrArg constantCoeff hWV
      rw [map_mul, w537358, one_mul, map_one] at this
      simpa using this
    simp only [w604323, zero_add, range_one, sum_singleton, hc, pow_zero, mul_one]
    linarith
  | succ N ih =>
    rw [hV]
    calc w604323 ν r (N + 1) (1 - (W - 1) * V)
        ≤ w604323 ν r (N + 1) 1 + w604323 ν r (N + 1) ((W - 1) * V) := w028618 ν hr _ _ _
      _ ≤ 1 + 1 / 2 * 2 := by
        refine add_le_add (w632746 ν hν _) ?_
        refine (w976897 ν hr N h0 V).trans ?_
        exact mul_le_mul (hW _) ih (w529091 ν hr _ _) (by norm_num)
      _ = 2 := by norm_num

theorem w655699 (hν : ν 1 ≤ 1) (hr : 0 < r) {W V : PowerSeries R} (hWV : W * V = 1)
    (w537358 : constantCoeff W = 1) (hW : ∀ N, w604323 ν r N (W - 1) ≤ 1 / 2) (j n : ℕ) :
    ν (coeff n (W ^ j)) ≤ 2 ^ j / r ^ n ∧ ν (coeff n (V ^ j)) ≤ 2 ^ j / r ^ n := by
  have hrn : 0 < r ^ n := pow_pos hr n
  have key : ∀ q : PowerSeries R, w604323 ν r n q ≤ 2 → ν (coeff n (q ^ j)) ≤ 2 ^ j / r ^ n := by
    intro q hq
    rw [le_div_iff₀ hrn]
    refine (w013537 ν hr.le le_rfl _).trans ?_
    exact (w641173 ν hν hr.le n j q).trans
      (pow_le_pow_left₀ (w529091 ν hr.le n q) hq j)
  refine ⟨key W ?_, key V (w192311 ν hν hr.le hWV w537358 hW n)⟩
  calc w604323 ν r n W = w604323 ν r n (1 + (W - 1)) := by rw [add_sub_cancel]
    _ ≤ w604323 ν r n 1 + w604323 ν r n (W - 1) := w988222  ν hr.le _ _ _
    _ ≤ 1 + 1 / 2 := add_le_add (w632746 ν hν n) (hW n)
    _ ≤ 2 := by norm_num

end w439130.w705092.w541206.v228379.w031966
