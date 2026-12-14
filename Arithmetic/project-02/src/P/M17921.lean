import Mathlib

noncomputable section

open PowerSeries Finset

namespace w439130.w705092.w541206.v476208.w321728

section

variable {E : Type} [Field E] {v : AbsoluteValue E ℝ} {r : ℝ}

variable (v) in
private def w556623 (r : ℝ) (W : ℕ) (q : PowerSeries E) : ℝ :=
  ∑ k ∈ range (W + 1), v (coeff k q) * r ^ k

private theorem w420225 (hr : 0 ≤ r) (W : ℕ) (q : PowerSeries E) : 0 ≤ w556623 v r W q :=
  sum_nonneg fun k _ => mul_nonneg (v.nonneg _) (pow_nonneg hr k)

private theorem w022002 (hr : 0 ≤ r) {W k : ℕ} (hk : k ≤ W) (q : PowerSeries E) :
    v (coeff k q) * r ^ k ≤ w556623 v r W q :=
  single_le_sum (f := fun k => v (coeff k q) * r ^ k) (fun k _ => mul_nonneg (v.nonneg _) (pow_nonneg hr k))
    (mem_range.mpr (by omega))

private theorem w431798 (hr : 0 ≤ r) {W W' : ℕ} (h : W ≤ W') (q : PowerSeries E) :
    w556623 v r W q ≤ w556623 v r W' q :=
  sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.mpr (by have := mem_range.mp hx; omega))
    fun k _ _ => mul_nonneg (v.nonneg _) (pow_nonneg hr k)

private theorem w241566 (hr : 0 ≤ r) (W : ℕ) (p q : PowerSeries E) :
    w556623 v r W (p + q) ≤ w556623 v r W p + w556623 v r W q := by
  unfold w556623
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (v.add_le _ _) (pow_nonneg hr k)

private theorem w572753 (W : ℕ) (q : PowerSeries E) : w556623 v r W (-q) = w556623 v r W q := by
  unfold w556623
  simp only [map_neg, AbsoluteValue.map_neg]

private theorem w057833 (hr : 0 ≤ r) (W : ℕ) (p q : PowerSeries E) :
    w556623 v r W (p - q) ≤ w556623 v r W p + w556623 v r W q := by
  rw [sub_eq_add_neg, ← w572753 (q := q)]
  exact w241566 hr W p (-q)

private theorem w876366 (W : ℕ) (c : E) (q : PowerSeries E) :
    w556623 v r W (C c * q) = v c * w556623 v r W q := by
  unfold w556623
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [coeff_C_mul, map_mul, mul_assoc]

private theorem w124119 (hr : 0 ≤ r) (W : ℕ) {ι : Type} (s : Finset ι) (p : ι → PowerSeries E) :
    w556623 v r W (∑ i ∈ s, p i) ≤ ∑ i ∈ s, w556623 v r W (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w556623]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (w241566 hr W _ _).trans (add_le_add_right ih _)

private theorem w616015 (W : ℕ) : w556623 v r W 1 = 1 := by
  unfold w556623
  rw [sum_range_succ']
  simp [coeff_one]

private theorem w974780 (W : ℕ) (q : PowerSeries E) :
    w556623 v r (W + 1) (X * q) = r * w556623 v r W q := by
  unfold w556623
  rw [sum_range_succ', mul_sum]
  simp only [coeff_succ_X_mul, coeff_zero_X_mul, map_zero, zero_mul, add_zero, pow_succ]
  exact sum_congr rfl fun k _ => by ring

private theorem w276924 (q : PowerSeries E) : w556623 v r 0 (X * q) = 0 := by
  simp [w556623, coeff_zero_X_mul]

private theorem w489333 (hr : 0 ≤ r) (W : ℕ) (q : PowerSeries E) :
    w556623 v r W (X * q) ≤ r * w556623 v r W q := by
  cases W with
  | zero => rw [w276924]; exact mul_nonneg hr (w420225 hr _ _)
  | succ W =>
    rw [w974780]
    exact mul_le_mul_of_nonneg_left (w431798 hr (by omega) q) hr

private theorem w215686 (hr : 0 ≤ r) (W j : ℕ) (q : PowerSeries E) :
    w556623 v r W (X ^ j * q) ≤ r ^ j * w556623 v r W q := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    exact (w489333 hr W _).trans (mul_le_mul_of_nonneg_left ih hr)

private theorem w233693 (hr : 0 ≤ r) (W : ℕ) {j : ℕ} (hj : 1 ≤ j) (q : PowerSeries E) :
    w556623 v r (W + 1) (X ^ j * q) ≤ r ^ j * w556623 v r W q := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [pow_succ', mul_assoc, w974780, pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left (w215686 hr W i q) hr

private theorem w600875 (hr : 0 ≤ r) (W : ℕ) (p q : PowerSeries E) :
    w556623 v r W (p * q) ≤ w556623 v r W p * w556623 v r W q := by
  unfold w556623
  rw [sum_mul_sum]
  set g : ℕ → ℕ → ℝ := fun i j => (v (coeff i p) * r ^ i) * (v (coeff j q) * r ^ j) with hg
  have hg0 : ∀ i j, 0 ≤ g i j := fun i j =>
    mul_nonneg (mul_nonneg (v.nonneg _) (pow_nonneg hr i)) (mul_nonneg (v.nonneg _) (pow_nonneg hr j))
  calc ∑ k ∈ range (W + 1), v (coeff k (p * q)) * r ^ k
      ≤ ∑ k ∈ range (W + 1), ∑ i ∈ range (k + 1), g i (k - i) := by
        refine sum_le_sum fun k _ => ?_
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine (mul_le_mul_of_nonneg_right (v.sum_le _ _) (pow_nonneg hr k)).trans (le_of_eq ?_)
        rw [sum_mul]
        refine sum_congr rfl fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [hg, map_mul, show r ^ k = r ^ i * r ^ (k - i) by rw [← pow_add]; congr 1; omega]
        ring
    _ = ∑ i ∈ range (W + 1), ∑ k ∈ Ico i (W + 1), g i (k - i) := by
        simp only [range_eq_Ico]
        exact (sum_Ico_Ico_comm 0 (W + 1) fun i k => g i (k - i)).symm
    _ ≤ ∑ i ∈ range (W + 1), ∑ j ∈ range (W + 1), g i j := by
        refine sum_le_sum fun i hi => ?_
        rw [sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel_left]
        exact sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.mpr (by have := mem_range.mp hx; omega))
          fun j _ _ => hg0 i j

private theorem w577427 (hr : 0 ≤ r) (W : ℕ) {p q : PowerSeries E} (hp : constantCoeff p = 0)
    (hq : constantCoeff q = 0) : w556623 v r (W + 1) (p * q) ≤ w556623 v r W p * w556623 v r W q := by
  obtain ⟨p', rfl⟩ := X_dvd_iff.mpr hp
  obtain ⟨q', rfl⟩ := X_dvd_iff.mpr hq
  rw [show X * p' * (X * q') = X * (X * (p' * q')) by ring, w974780]
  cases W with
  | zero => rw [w276924, w276924]; simp
  | succ W =>
    rw [w974780, w974780, w974780]
    calc r * (r * w556623 v r W (p' * q'))
        ≤ r * (r * (w556623 v r W p' * w556623 v r W q')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (w600875 hr W p' q') hr) hr
      _ = r * w556623 v r W p' * (r * w556623 v r W q') := by ring

private theorem w947163 (hr : 0 ≤ r) (W n : ℕ) (p : PowerSeries E) :
    w556623 v r W (p ^ n) ≤ w556623 v r W p ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, w616015]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (w600875 hr W _ _).trans
      (mul_le_mul_of_nonneg_right ih (w420225 hr W p))

private theorem w811356 (hr : 0 ≤ r) (W : ℕ) {p q : PowerSeries E} {x y : ℝ}
    (hp : w556623 v r W (p - 1) ≤ x) (hq : w556623 v r W (q - 1) ≤ y) :
    w556623 v r W (p * q - 1) ≤ (1 + x) * (1 + y) - 1 := by
  have h0p := w420225 (v := v) hr W (p - 1)
  have h0q := w420225 (v := v) hr W (q - 1)
  rw [show p * q - 1 = (p - 1) * (q - 1) + (p - 1) + (q - 1) by ring]
  calc w556623 v r W ((p - 1) * (q - 1) + (p - 1) + (q - 1))
      ≤ w556623 v r W (p - 1) * w556623 v r W (q - 1) + w556623 v r W (p - 1)
          + w556623 v r W (q - 1) :=
        (w241566 hr W _ _).trans (add_le_add_left ((w241566 hr W _ _).trans
          (add_le_add_left (w600875 hr W _ _) _)) _)
    _ ≤ x * y + x + y := by nlinarith
    _ = (1 + x) * (1 + y) - 1 := by ring

private theorem w073088 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    (1 + x) ^ n - 1 ≤ x * (2 ^ n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ (1 + x) ^ n := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    rw [pow_succ, pow_succ]
    nlinarith

private theorem w612481 (hr : 0 ≤ r) (W : ℕ) {p : PowerSeries E} {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hp : w556623 v r W (p - 1) ≤ x) (n : ℕ) : w556623 v r W (p ^ n - 1) ≤ x * 2 ^ n := by
  have key : w556623 v r W (p ^ n - 1) ≤ (1 + x) ^ n - 1 := by
    induction n with
    | zero => simp [w556623]
    | succ n ih =>
      rw [pow_succ]
      exact (w811356 hr W ih hp).trans (le_of_eq (by ring))
  have := w073088 hx0 hx1 n
  nlinarith

private theorem w324240 {q : PowerSeries E} (hq : constantCoeff q = 1) {B c : ℝ}
    (hB : 0 < B) (hc : 2 ≤ c) (W : ℕ) (w713750 : ∀ k ≤ W, v (coeff k q) ≤ B ^ k) :
    w556623 v (1 / (B * c)) W (q - 1) ≤ 2 / c := by
  have hc0 : 0 < c := by linarith
  unfold w556623
  rw [sum_range_succ']
  have h0 : coeff 0 (q - 1) = 0 := by simp [hq]
  rw [h0, map_zero, zero_mul, add_zero]
  calc ∑ k ∈ range W, v (coeff (k + 1) (q - 1)) * (1 / (B * c)) ^ (k + 1)
      ≤ ∑ k ∈ range W, (1 / c) * (1 / 2) ^ k := by
        refine sum_le_sum fun k hk => ?_
        have hk' : k + 1 ≤ W := mem_range.mp hk
        simp only [map_sub, coeff_one, Nat.add_one_ne_zero, ↓reduceIte, sub_zero]
        calc v (coeff (k + 1) q) * (1 / (B * c)) ^ (k + 1) ≤ B ^ (k + 1) * (1 / (B * c)) ^ (k + 1) :=
              mul_le_mul_of_nonneg_right (w713750 _ hk') (by positivity)
          _ = (1 / c) * (1 / c) ^ k := by rw [← mul_pow, ← pow_succ']; congr 1; field_simp
          _ ≤ (1 / c) * (1 / 2) ^ k := by
              gcongr
    _ = (1 / c) * ∑ k ∈ range W, (1 / 2 : ℝ) ^ k := by rw [mul_sum]
    _ ≤ (1 / c) * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le W) (by positivity)
    _ = 2 / c := by ring

end

private theorem w509039 {E : Type} [Field E] (v : AbsoluteValue E ℝ) {ι : Type} (L : Finset ι) (h : ι → E) (w e f : ι → ℕ) (a b : ℕ)
    (Y Z : PowerSeries E) (B : ℝ) (w597482 : PowerSeries.constantCoeff Y = 1) (w019127 : PowerSeries.constantCoeff Z = 1)
    (hrel : Z ^ a - Y ^ b + ∑ i ∈ L, PowerSeries.C (h i) * PowerSeries.X ^ w i * Y ^ e i * Z ^ f i = 0)
    (hw : ∀ i ∈ L, 1 ≤ w i ∧ w i ≤ a * b) (hinj : Set.InjOn w L) (he : ∀ i ∈ L, e i ≤ b) (hf : ∀ i ∈ L, f i ≤ a)
    (hB : 0 < B) (hY : ∀ k, v (PowerSeries.coeff k Y) ≤ B ^ k) (w512847 : ∀ k ≤ a * b, v (PowerSeries.coeff k Z) ≤ B ^ k) (ha : 1 ≤ a) :
    ∑ i ∈ L, v (h i) * (1 / (B * (8 * 2 ^ a * 2 ^ b))) ^ w i ≤ 1 := by
  classical
  set t : ℝ := 2 ^ a with ht
  set u : ℝ := 2 ^ b with hu
  have w342257 : 2 ≤ t := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
  have hu1 : 1 ≤ u := one_le_pow₀ (by norm_num)
  set c0 : ℝ := 8 * t * u with hc0
  have w697155 : 2 ≤ c0 := by nlinarith
  set ρ : ℝ := 1 / (B * c0) with hρ
  have w401770 : 0 ≤ ρ := by positivity
  have w212592 : w556623 v ρ (a * b) (Y - 1) ≤ 2 / c0 :=
    w324240 w597482 hB w697155 (a * b) fun k _ => hY k
  have w799734 : w556623 v ρ (a * b) (Z - 1) ≤ 2 / c0 :=
    w324240 w019127 hB w697155 (a * b) w512847
  have w452736 : 0 ≤ 2 / c0 := by positivity
  have w237831 : 2 / c0 ≤ 1 := by rw [div_le_one (by linarith)]; exact w697155
  have hxu : 2 / c0 * u = 1 / (4 * t) := by rw [hc0]; field_simp; ring
  have hxt : 2 / c0 * t = 1 / (4 * u) := by rw [hc0]; field_simp; ring
  have w428733 : 1 / (4 * t) ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have w361062 : 1 / (4 * u) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have w099323 : w556623 v ρ (a * b) (Y ^ b - 1) ≤ 2 / c0 * u :=
    w612481 w401770 (a * b) w452736 w237831 w212592 b
  have w660618 : w556623 v ρ (a * b) (Z ^ a - 1) ≤ 2 / c0 * t :=
    w612481 w401770 (a * b) w452736 w237831 w799734 a
  have hP : ∀ i ∈ L, w556623 v ρ (a * b) (Y ^ e i * Z ^ f i - 1) ≤ 1 / 2 := by
    intro i hi
    have h1 := w612481 w401770 (a * b) w452736 w237831 w212592 (e i)
    have h2 := w612481 w401770 (a * b) w452736 w237831 w799734 (f i)
    have w681963 : (2 : ℝ) ^ e i ≤ u := pow_le_pow_right₀ (by norm_num) (he i hi)
    have hf' : (2 : ℝ) ^ f i ≤ t := pow_le_pow_right₀ (by norm_num) (hf i hi)
    have hx1 : 2 / c0 * 2 ^ e i ≤ 1 / 8 := by
      calc 2 / c0 * 2 ^ e i ≤ 2 / c0 * u := mul_le_mul_of_nonneg_left w681963 w452736
        _ ≤ 1 / 8 := by rw [hxu]; exact w428733
    have hx2 : 2 / c0 * 2 ^ f i ≤ 1 / 4 := by
      calc 2 / c0 * 2 ^ f i ≤ 2 / c0 * t := mul_le_mul_of_nonneg_left hf' w452736
        _ ≤ 1 / 4 := by rw [hxt]; exact w361062
    have w132172 : 0 ≤ 2 / c0 * 2 ^ e i := by positivity
    have w108158 : 0 ≤ 2 / c0 * 2 ^ f i := by positivity
    refine (w811356 w401770 (a * b) h1 h2).trans ?_
    nlinarith
  set S := ∑ i ∈ L, v (h i) * ρ ^ w i with hS
  set Φ : PowerSeries E := ∑ i ∈ L, C (h i) * X ^ w i with hΦ
  set D : PowerSeries E := ∑ i ∈ L, C (h i) * (X ^ w i * (Y ^ e i * Z ^ f i - 1)) with hD
  have w355875 : Φ = (Y ^ b - 1) - (Z ^ a - 1) - D := by
    have hsplit : ∑ i ∈ L, C (h i) * X ^ w i * Y ^ e i * Z ^ f i = Φ + D := by
      rw [hΦ, hD, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    linear_combination hrel - hsplit
  have hcoeff : ∀ i ∈ L, coeff (w i) Φ = h i := by
    intro i hi
    rw [hΦ, map_sum]
    simp only [coeff_C_mul_X_pow]
    rw [sum_eq_single i]
    · simp
    · intro j hj hji
      rw [ite_eq_right_iff]
      intro heq
      exact absurd (hinj hj hi heq.symm) hji
    · intro hi'
      exact absurd hi hi'
  have w339505 : S ≤ w556623 v ρ (a * b) Φ := by
    calc S = ∑ i ∈ L, v (coeff (w i) Φ) * ρ ^ w i := sum_congr rfl fun i hi => by rw [hcoeff i hi]
      _ = ∑ k ∈ L.image w, v (coeff k Φ) * ρ ^ k := (sum_image (f := fun k => v (coeff k Φ) * ρ ^ k) fun x hx y hy hxy => hinj hx hy hxy).symm
      _ ≤ w556623 v ρ (a * b) Φ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => mul_nonneg (v.nonneg _) (pow_nonneg w401770 k)
        intro k hk
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
        exact mem_range.mpr (by have := (hw i hi).2; omega)
  have w348618 : w556623 v ρ (a * b) D ≤ S / 2 := by
    calc w556623 v ρ (a * b) D
        ≤ ∑ i ∈ L, w556623 v ρ (a * b) (C (h i) * (X ^ w i * (Y ^ e i * Z ^ f i - 1))) :=
          w124119 w401770 _ _ _
      _ ≤ ∑ i ∈ L, v (h i) * ρ ^ w i * (1 / 2) := by
          refine sum_le_sum fun i hi => ?_
          rw [w876366, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (v.nonneg _)
          exact (w215686 w401770 _ _ _).trans
            (mul_le_mul_of_nonneg_left (hP i hi) (pow_nonneg w401770 _))
      _ = S / 2 := by rw [hS, ← sum_mul]; ring
  have w983259 : w556623 v ρ (a * b) Φ ≤ 2 / c0 * u + 2 / c0 * t + S / 2 := by
    rw [w355875]
    refine (w057833 w401770 _ _ _).trans ?_
    have := w057833 (v := v) w401770 (a * b) (Y ^ b - 1) (Z ^ a - 1)
    linarith
  have hS0 : 0 ≤ S := sum_nonneg fun i _ => mul_nonneg (v.nonneg _) (pow_nonneg w401770 _)
  linarith

theorem w427913 {E : Type} [Field E] (v : AbsoluteValue E ℝ) {ι : Type} (L : Finset ι) (h : ι → E) (w e f : ι → ℕ) (a b : ℕ)
    (Y Z : PowerSeries E) (B : ℝ) (w597482 : PowerSeries.constantCoeff Y = 1) (w019127 : PowerSeries.constantCoeff Z = 1)
    (hrel : Z ^ a - Y ^ b + ∑ i ∈ L, PowerSeries.C (h i) * PowerSeries.X ^ w i * Y ^ e i * Z ^ f i = 0)
    (hw : ∀ i ∈ L, 1 ≤ w i ∧ w i ≤ a * b) (hinj : Set.InjOn w L) (he : ∀ i ∈ L, e i ≤ b) (hf : ∀ i ∈ L, f i ≤ a)
    (hB : 0 < B) (hY : ∀ k, v (PowerSeries.coeff k Y) ≤ B ^ k) (w512847 : ∀ k ≤ a * b, v (PowerSeries.coeff k Z) ≤ B ^ k)
    (hva : 1 ≤ v a) (k : ℕ) : v (PowerSeries.coeff k Z) ≤ (B * 2 ^ (4 * a + 2 * b + 6)) ^ k := by
  classical
  have ha : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0
      norm_num at hva
    · exact h0
  have hS := w509039 v L h w e f a b Y Z B w597482 w019127 hrel hw hinj he hf hB hY w512847 ha
  set t : ℝ := 2 ^ a with ht
  set u : ℝ := 2 ^ b with hu
  have w342257 : 2 ≤ t := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
  have hu1 : 1 ≤ u := one_le_pow₀ (by norm_num)
  have hat : (a : ℝ) ≤ t := by
    rw [ht]
    exact_mod_cast (Nat.lt_two_pow_self).le
  set c0 : ℝ := 8 * t * u with hc0
  set c1 : ℝ := 64 * t ^ 4 * u ^ 2 with hc1
  have w780043 : (2 : ℝ) ^ (4 * a + 2 * b + 6) = c1 := by
    rw [hc1, ht, hu, pow_add, pow_add, pow_mul', pow_mul']
    norm_num
    ring
  have w859113 : 2 ≤ c1 := by
    have h1 : 1 ≤ t ^ 4 := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ u ^ 2 := one_le_pow₀ hu1
    have h3 : 1 ≤ t ^ 4 * u ^ 2 := one_le_mul_of_one_le_of_one_le h1 h2
    rw [hc1]
    linarith
  set ρ : ℝ := 1 / (B * c0) with hρ
  set r : ℝ := 1 / (B * c1) with hr
  have w401770 : 0 ≤ ρ := by positivity
  have hr0 : 0 ≤ r := by positivity
  have w777082 : c0 ≠ 0 := by positivity
  have w720581 : c1 ≠ 0 := by positivity
  have w068587 : B ≠ 0 := hB.ne'
  have w667763 : r = ρ * (c0 / c1) := by
    rw [hr, hρ]
    field_simp
  have w190203 : 0 ≤ c0 / c1 := by positivity
  have w094685 : c0 / c1 ≤ 1 := by
    rw [div_le_one (by positivity), hc0, hc1]
    have h1 : 1 ≤ t ^ 3 * u := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hu1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * t * u)
    nlinarith
  have hH : ∑ i ∈ L, v (h i) * r ^ w i ≤ c0 / c1 := by
    calc ∑ i ∈ L, v (h i) * r ^ w i ≤ ∑ i ∈ L, v (h i) * ρ ^ w i * (c0 / c1) := by
          refine sum_le_sum fun i hi => ?_
          rw [w667763, mul_pow, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (v.nonneg _)
          exact mul_le_mul_of_nonneg_left (pow_le_of_le_one w190203 w094685 (by have := (hw i hi).1; omega))
            (pow_nonneg w401770 _)
      _ = (∑ i ∈ L, v (h i) * ρ ^ w i) * (c0 / c1) := by rw [sum_mul]
      _ ≤ 1 * (c0 / c1) := mul_le_mul_of_nonneg_right hS w190203
      _ = c0 / c1 := one_mul _
  have w452736 : 0 ≤ 2 / c1 := by positivity
  have w237831 : 2 / c1 ≤ 1 := by rw [div_le_one (by linarith)]; exact w859113
  have w939600 : ∀ W, w556623 v r W (Y - 1) ≤ 2 / c1 := fun W =>
    w324240 w597482 hB w859113 W fun k _ => hY k
  set δ : PowerSeries E := Z - 1 with hδ
  set T : PowerSeries E := ∑ j ∈ range a, (Z ^ j - 1) with hT
  have w522544 : constantCoeff δ = 0 := by rw [hδ, map_sub, w019127, map_one, sub_self]
  have w404670 : constantCoeff T = 0 := by
    rw [hT, map_sum]
    exact sum_eq_zero fun j _ => by rw [map_sub, map_pow, w019127, one_pow, map_one, sub_self]
  have w759487 : C (a : E) * δ = (Y ^ b - 1) - δ * T - ∑ i ∈ L, C (h i) * X ^ w i * Y ^ e i * Z ^ f i := by
    have hg : (∑ j ∈ range a, Z ^ j) * (Z - 1) = Z ^ a - 1 := geom_sum_mul Z a
    have w553500 : ∑ j ∈ range a, Z ^ j = T + C (a : E) := by
      rw [hT, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, map_natCast]
      ring
    rw [w553500] at hg
    linear_combination hg + hrel
  set η : ℝ := 1 / (2 * t ^ 2) with hη
  have w458178 : 0 ≤ η := by positivity
  have w430726 : η * t ^ 2 = 1 / 2 := by rw [hη]; field_simp
  have w387727 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    nlinarith
  have hind : ∀ W, w556623 v r W δ ≤ η := by
    intro W
    induction W with
    | zero =>
      have : w556623 v r 0 δ = 0 := by simp [w556623, w522544]
      rw [this]
      exact w458178
    | succ W ih =>
      have w602375 : w556623 v r W T ≤ a * (η * t) := by
        refine (w124119 hr0 W _ _).trans ?_
        calc ∑ j ∈ range a, w556623 v r W (Z ^ j - 1) ≤ ∑ j ∈ range a, η * t := by
              refine sum_le_sum fun j hj => ?_
              refine (w612481 hr0 W w458178 w387727 ih j).trans ?_
              refine mul_le_mul_of_nonneg_left ?_ w458178
              exact pow_le_pow_right₀ (by norm_num) (mem_range.mp hj).le
          _ = a * (η * t) := by rw [sum_const, card_range, nsmul_eq_mul]
      have w903400 : w556623 v r (W + 1) (δ * T) ≤ η * (a * (η * t)) :=
        (w577427 hr0 W w522544 w404670).trans
          (mul_le_mul ih w602375 (w420225 hr0 W T) w458178)
      have w099323 : w556623 v r (W + 1) (Y ^ b - 1) ≤ 2 / c1 * u :=
        w612481 hr0 (W + 1) w452736 w237831 (w939600 (W + 1)) b
      have hYW : w556623 v r W Y ≤ 2 := by
        have := w241566 (v := v) hr0 W (Y - 1) 1
        rw [sub_add_cancel, w616015] at this
        linarith [w939600 W]
      have hZW : w556623 v r W Z ≤ 2 := by
        have := w241566 (v := v) hr0 W δ 1
        rw [hδ, sub_add_cancel, w616015] at this
        linarith
      have hsum : w556623 v r (W + 1) (∑ i ∈ L, C (h i) * X ^ w i * Y ^ e i * Z ^ f i)
          ≤ c0 / c1 * (u * t) := by
        refine (w124119 hr0 _ _ _).trans ?_
        calc ∑ i ∈ L, w556623 v r (W + 1) (C (h i) * X ^ w i * Y ^ e i * Z ^ f i)
            ≤ ∑ i ∈ L, v (h i) * r ^ w i * (u * t) := by
              refine sum_le_sum fun i hi => ?_
              rw [show C (h i) * X ^ w i * Y ^ e i * Z ^ f i = C (h i) * (X ^ w i * (Y ^ e i * Z ^ f i)) by ring,
                w876366, mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (v.nonneg _)
              refine (w233693 hr0 W (hw i hi).1 _).trans ?_
              refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 _)
              have w356727 : w556623 v r W (Y ^ e i) ≤ u :=
                (w947163 hr0 W _ _).trans ((pow_le_pow_left₀ (w420225 hr0 W Y) hYW _).trans
                  (pow_le_pow_right₀ (by norm_num) (he i hi)))
              have w179284 : w556623 v r W (Z ^ f i) ≤ t :=
                (w947163 hr0 W _ _).trans ((pow_le_pow_left₀ (w420225 hr0 W Z) hZW _).trans
                  (pow_le_pow_right₀ (by norm_num) (hf i hi)))
              exact (w600875 hr0 W _ _).trans
                (mul_le_mul w356727 w179284 (w420225 hr0 W _) (by linarith))
          _ = (∑ i ∈ L, v (h i) * r ^ w i) * (u * t) := by rw [sum_mul]
          _ ≤ c0 / c1 * (u * t) := mul_le_mul_of_nonneg_right hH (by positivity)
      have w137697 : v (a : E) * w556623 v r (W + 1) δ ≤ 2 / c1 * u + η * (a * (η * t)) + c0 / c1 * (u * t) := by
        rw [← w876366, w759487]
        have h1 := w057833 (v := v) hr0 (W + 1) (Y ^ b - 1 - δ * T)
          (∑ i ∈ L, C (h i) * X ^ w i * Y ^ e i * Z ^ f i)
        have h2 := w057833 (v := v) hr0 (W + 1) (Y ^ b - 1) (δ * T)
        linarith
      have e1 : 2 / c1 * u = η * (1 / (16 * t ^ 2 * u)) := by rw [hη, hc1]; field_simp; ring
      have e2 : c0 / c1 * (u * t) = η / 4 := by rw [hη, hc0, hc1]; field_simp; ring
      have w694113 : η * (a * (η * t)) ≤ η / 2 := by
        have h1 : η * (a * (η * t)) ≤ η * (t * (η * t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hat (by positivity)) w458178
        have h2 : η * (t * (η * t)) = η * (η * t ^ 2) := by ring
        rw [h2, w430726] at h1
        linarith
      have w033666 : 1 / (16 * t ^ 2 * u) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have hnum : 2 / c1 * u + η * (a * (η * t)) + c0 / c1 * (u * t) ≤ η := by
        rw [e1, e2]
        have := mul_le_mul_of_nonneg_left w033666 w458178
        linarith
      have w705897 := w420225 (v := v) hr0 (W + 1) δ
      have hle := le_mul_of_one_le_left w705897 hva
      linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [coeff_zero_eq_constantCoeff_apply, w019127]
  · have w960916 : coeff k Z = coeff k δ := by
      rw [hδ, map_sub, coeff_one]
      simp [hk.ne']
    have h1 : v (coeff k Z) * r ^ k ≤ 1 := by
      rw [w960916]
      exact ((w022002 hr0 le_rfl δ).trans (hind k)).trans w387727
    rw [w780043]
    rw [hr, one_div_pow, mul_one_div, div_le_one (by positivity)] at h1
    exact h1

end w439130.w705092.w541206.v476208.w321728
