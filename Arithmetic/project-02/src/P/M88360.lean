import Mathlib

noncomputable section

open PowerSeries Finset

namespace w439130.w705092.w541206.v228379.w971563

variable {R : Type} [CommRing R]

def w556623 (ν : RingSeminorm R) (r : ℝ) (W : ℕ) (q : PowerSeries R) : ℝ :=
  ∑ k ∈ range (W + 1), ν (coeff k q) * r ^ k

variable {ν : RingSeminorm R} {r : ℝ}

theorem w420225 (hr : 0 ≤ r) (W : ℕ) (q : PowerSeries R) : 0 ≤ w556623 ν r W q :=
  sum_nonneg fun k _ => mul_nonneg (apply_nonneg ν _) (pow_nonneg hr k)

theorem w022002 (hr : 0 ≤ r) {W k : ℕ} (hk : k ≤ W) (q : PowerSeries R) :
    ν (coeff k q) * r ^ k ≤ w556623 ν r W q :=
  single_le_sum (f := fun k => ν (coeff k q) * r ^ k) (fun k _ => mul_nonneg (apply_nonneg ν _) (pow_nonneg hr k))
    (mem_range.mpr (by omega))

theorem w431798 (hr : 0 ≤ r) {W W' : ℕ} (h : W ≤ W') (q : PowerSeries R) :
    w556623 ν r W q ≤ w556623 ν r W' q :=
  sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.mpr (by have := mem_range.mp hx; omega))
    fun k _ _ => mul_nonneg (apply_nonneg ν _) (pow_nonneg hr k)

theorem w241566 (hr : 0 ≤ r) (W : ℕ) (p q : PowerSeries R) :
    w556623 ν r W (p + q) ≤ w556623 ν r W p + w556623 ν r W q := by
  unfold w556623
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (map_add_le_add ν _ _) (pow_nonneg hr k)

theorem w572753 (W : ℕ) (q : PowerSeries R) : w556623 ν r W (-q) = w556623 ν r W q := by
  unfold w556623
  simp only [map_neg, map_neg_eq_map]

theorem w057833 (hr : 0 ≤ r) (W : ℕ) (p q : PowerSeries R) :
    w556623 ν r W (p - q) ≤ w556623 ν r W p + w556623 ν r W q := by
  rw [sub_eq_add_neg, ← w572753 (q := q)]
  exact w241566 hr W p (-q)

theorem w474500 (hr : 0 ≤ r) (W : ℕ) (c : R) (q : PowerSeries R) :
    w556623 ν r W (C c * q) ≤ ν c * w556623 ν r W q := by
  unfold w556623
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [coeff_C_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (map_mul_le_mul ν _ _) (pow_nonneg hr k)

theorem w124119 (hr : 0 ≤ r) (W : ℕ) {ι : Type} (s : Finset ι) (p : ι → PowerSeries R) :
    w556623 ν r W (∑ i ∈ s, p i) ≤ ∑ i ∈ s, w556623 ν r W (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w556623]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (w241566 hr W _ _).trans (add_le_add le_rfl ih)

theorem w772483 (h1 : ν 1 ≤ 1) (W : ℕ) : w556623 ν r W 1 ≤ 1 := by
  unfold w556623
  rw [sum_range_succ']
  simp only [coeff_one, Nat.add_one_ne_zero, ↓reduceIte, map_zero, zero_mul, sum_const_zero, pow_zero, mul_one,
    zero_add]
  exact h1

private theorem w974780 (W : ℕ) (q : PowerSeries R) :
    w556623 ν r (W + 1) (X * q) = r * w556623 ν r W q := by
  unfold w556623
  rw [sum_range_succ', mul_sum]
  simp only [coeff_succ_X_mul, coeff_zero_X_mul, map_zero, zero_mul, add_zero, pow_succ]
  exact sum_congr rfl fun k _ => by ring

private theorem w276924 (q : PowerSeries R) : w556623 ν r 0 (X * q) = 0 := by
  simp [w556623, coeff_zero_X_mul]

private theorem w489333 (hr : 0 ≤ r) (W : ℕ) (q : PowerSeries R) :
    w556623 ν r W (X * q) ≤ r * w556623 ν r W q := by
  cases W with
  | zero => rw [w276924]; exact mul_nonneg hr (w420225 hr _ _)
  | succ W =>
    rw [w974780]
    exact mul_le_mul_of_nonneg_left (w431798 hr (by omega) q) hr

private theorem w215686 (hr : 0 ≤ r) (W j : ℕ) (q : PowerSeries R) :
    w556623 ν r W (X ^ j * q) ≤ r ^ j * w556623 ν r W q := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    exact (w489333 hr W _).trans (mul_le_mul_of_nonneg_left ih hr)

theorem w233693 (hr : 0 ≤ r) (hr1 : r ≤ 1) (W : ℕ) {e : ℕ} (he : 1 ≤ e) (q : PowerSeries R) :
    w556623 ν r (W + 1) (X ^ e * q) ≤ r * w556623 ν r W q := by
  obtain ⟨i, rfl⟩ : ∃ i, e = i + 1 := ⟨e - 1, by omega⟩
  rw [pow_succ', mul_assoc, w974780]
  refine mul_le_mul_of_nonneg_left ((w215686 hr W i q).trans ?_) hr
  exact mul_le_of_le_one_left (w420225 hr W q) (pow_le_one₀ hr hr1)

theorem w600875 (hr : 0 ≤ r) (W : ℕ) (p q : PowerSeries R) :
    w556623 ν r W (p * q) ≤ w556623 ν r W p * w556623 ν r W q := by
  unfold w556623
  rw [sum_mul_sum]
  set g : ℕ → ℕ → ℝ := fun i j => (ν (coeff i p) * r ^ i) * (ν (coeff j q) * r ^ j) with hg
  have hg0 : ∀ i j, 0 ≤ g i j := fun i j =>
    mul_nonneg (mul_nonneg (apply_nonneg ν _) (pow_nonneg hr i)) (mul_nonneg (apply_nonneg ν _) (pow_nonneg hr j))
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → R), ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [sum_insert hi, sum_insert hi]
      exact (map_add_le_add ν _ _).trans (add_le_add le_rfl ih)
  calc ∑ k ∈ range (W + 1), ν (coeff k (p * q)) * r ^ k
      ≤ ∑ k ∈ range (W + 1), ∑ i ∈ range (k + 1), g i (k - i) := by
        refine sum_le_sum fun k _ => ?_
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine (mul_le_mul_of_nonneg_right (hsum _ _) (pow_nonneg hr k)).trans ?_
        rw [sum_mul]
        refine sum_le_sum fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [hg, show r ^ k = r ^ i * r ^ (k - i) by rw [← pow_add]; congr 1; omega]
        calc ν (coeff i p * coeff (k - i) q) * (r ^ i * r ^ (k - i))
            ≤ (ν (coeff i p) * ν (coeff (k - i) q)) * (r ^ i * r ^ (k - i)) :=
              mul_le_mul_of_nonneg_right (map_mul_le_mul ν _ _) (by positivity)
          _ = ν (coeff i p) * r ^ i * (ν (coeff (k - i) q) * r ^ (k - i)) := by ring
    _ = ∑ i ∈ range (W + 1), ∑ k ∈ Ico i (W + 1), g i (k - i) := by
        simp only [range_eq_Ico]
        exact (sum_Ico_Ico_comm 0 (W + 1) fun i k => g i (k - i)).symm
    _ ≤ ∑ i ∈ range (W + 1), ∑ j ∈ range (W + 1), g i j := by
        refine sum_le_sum fun i hi => ?_
        rw [sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel_left]
        exact sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.mpr (by have := mem_range.mp hx; omega))
          fun j _ _ => hg0 i j

theorem w577427 (hr : 0 ≤ r) (W : ℕ) {p q : PowerSeries R} (hp : constantCoeff p = 0)
    (hq : constantCoeff q = 0) : w556623 ν r (W + 1) (p * q) ≤ w556623 ν r W p * w556623 ν r W q := by
  obtain ⟨p', rfl⟩ := X_dvd_iff.mpr hp
  obtain ⟨q', rfl⟩ := X_dvd_iff.mpr hq
  rw [show X * p' * (X * q') = X * (X * (p' * q')) by ring, w974780]
  cases W with
  | zero => rw [w276924, w276924]; simp
  | succ W =>
    rw [w974780, w974780, w974780]
    calc r * (r * w556623 ν r W (p' * q'))
        ≤ r * (r * (w556623 ν r W p' * w556623 ν r W q')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (w600875 hr W p' q') hr) hr
      _ = r * w556623 ν r W p' * (r * w556623 ν r W q') := by ring

private theorem w811356 (hr : 0 ≤ r) (W : ℕ) {p q : PowerSeries R} {x y : ℝ}
    (hp : w556623 ν r W (p - 1) ≤ x) (hq : w556623 ν r W (q - 1) ≤ y) :
    w556623 ν r W (p * q - 1) ≤ (1 + x) * (1 + y) - 1 := by
  have h0p := w420225 (ν := ν) hr W (p - 1)
  have h0q := w420225 (ν := ν) hr W (q - 1)
  rw [show p * q - 1 = (p - 1) * (q - 1) + (p - 1) + (q - 1) by ring]
  calc w556623 ν r W ((p - 1) * (q - 1) + (p - 1) + (q - 1))
      ≤ w556623 ν r W (p - 1) * w556623 ν r W (q - 1) + w556623 ν r W (p - 1)
          + w556623 ν r W (q - 1) :=
        (w241566 hr W _ _).trans (add_le_add_left ((w241566 hr W _ _).trans
          (add_le_add_left (w600875 hr W _ _) _)) _)
    _ ≤ x * y + x + y := by nlinarith
    _ = (1 + x) * (1 + y) - 1 := by ring

theorem w612481 (hr : 0 ≤ r) (W : ℕ) {p : PowerSeries R} {x : ℝ}
    (hp : w556623 ν r W (p - 1) ≤ x) (n : ℕ) : w556623 ν r W (p ^ n - 1) ≤ (1 + x) ^ n - 1 := by
  induction n with
  | zero => simp [w556623]
  | succ n ih =>
    rw [pow_succ]
    exact (w811356 hr W ih hp).trans (le_of_eq (by ring))

theorem w947163 (hr : 0 ≤ r) (h1 : ν 1 ≤ 1) (W : ℕ) {p : PowerSeries R} {x : ℝ}
    (hp : w556623 ν r W (p - 1) ≤ x) (n : ℕ) : w556623 ν r W (p ^ n) ≤ (1 + x) ^ n := by
  have h := w612481 hr W hp n
  calc w556623 ν r W (p ^ n) = w556623 ν r W (1 + (p ^ n - 1)) := by rw [add_sub_cancel]
    _ ≤ w556623 ν r W 1 + w556623 ν r W (p ^ n - 1) := w241566        hr W _ _
    _ ≤ 1 + ((1 + x) ^ n - 1) := add_le_add (w772483 h1 W) h
    _ = (1 + x) ^ n := by ring

theorem w073088 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    (1 + x) ^ n - 1 ≤ n * 2 ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (1 + x) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have h3 : ((1 + x) ^ n - 1) * (1 + x) ≤ (n * 2 ^ n * x) * 2 :=
      mul_le_mul ih (by linarith) (by linarith) (by positivity)
    push_cast
    rw [pow_succ, pow_succ]
    nlinarith

end w439130.w705092.w541206.v228379.w971563
