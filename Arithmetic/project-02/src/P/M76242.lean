import P.M82031

open scoped ENNReal

namespace w439130.w286904

private lemma w010759 {x : ℝ} (hx : 0 < x) : (1 - Real.exp (-x))⁻¹ ≤ 1 / x + 1 := by
  have hu : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have hle : (x + 1) * Real.exp (-x) ≤ 1 := by
    calc (x + 1) * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos _).le
      _ = 1 := by rw [mul_comm, hu]
  have hpos : 0 < 1 - Real.exp (-x) := by
    have : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
    linarith
  rw [inv_eq_one_div, div_le_iff₀ hpos, div_add_one hx.ne', div_mul_eq_mul_div, le_div_iff₀ hx]
  nlinarith

private lemma w254526 {t i : ℝ} (ht : 0 < t) (hi : 0 < i) :
    Real.exp (-i / t) * (1 - Real.exp (-i / t))⁻¹ ≤ t / i := by
  set w := Real.exp (-i / t) with hw
  have hu : Real.exp (i / t) * w = 1 := by rw [hw, ← Real.exp_add, neg_div]; simp
  have hle : (i / t + 1) * w ≤ 1 := by
    calc (i / t + 1) * w ≤ Real.exp (i / t) * w :=
          mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le
      _ = 1 := hu
  have hw1 : w < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hi) ht)
  have hpos : 0 < 1 - w := by linarith
  have key : i * w + t * w ≤ t := by
    have := mul_le_mul_of_nonneg_left hle ht.le
    have e : t * ((i / t + 1) * w) = i * w + t * w := by field_simp
    linarith
  rw [← div_eq_mul_inv, div_le_div_iff₀ hpos hi]
  nlinarith

private lemma w323239 (t : ℝ) (n : ℕ) : Real.exp (-1 / t) ^ n = Real.exp (-(n : ℝ) / t) := by
  rw [← Real.exp_nat_mul]; congr 1; ring

private lemma w070854 (p m D i a : ℕ) {T : ℝ} (hT : 0 < T) (hp : 0 < p) :
    ∑' s : ℕ, v455516 p m T ^ (D * p ^ m + (a + 1) * (i * p ^ m + s)) ≤
      ENNReal.ofReal (Real.exp (-D / T) * (T * p ^ m * (Real.exp (-i / T) ^ (a + 1) / (a + 1)) +
        Real.exp (-i / T) ^ (a + 1))) := by
  have w527694 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hp) m
  have w217079 : 0 < T * (p : ℝ) ^ m := mul_pos hT w527694
  have hr0 : 0 ≤ Real.exp (-1 / (T * p ^ m)) := (Real.exp_pos _).le
  have w094685 : Real.exp (-1 / (T * p ^ m)) ^ (a + 1) < 1 := by
    rw [w323239]
    exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by push_cast; linarith) w217079)
  have hsum := (hasSum_geometric_of_lt_one (pow_nonneg hr0 (a + 1)) w094685).mul_left
    (Real.exp (-1 / (T * p ^ m)) ^ (D * p ^ m + (a + 1) * (i * p ^ m)))
  have w220495 : ∀ s : ℕ, v455516 p m T ^ (D * p ^ m + (a + 1) * (i * p ^ m + s)) =
      ENNReal.ofReal (Real.exp (-1 / (T * p ^ m)) ^ (D * p ^ m + (a + 1) * (i * p ^ m)) *
        (Real.exp (-1 / (T * p ^ m)) ^ (a + 1)) ^ s) := by
    intro s
    rw [show v455516 p m T = ENNReal.ofReal (Real.exp (-1 / (T * p ^ m))) from rfl,
      ← ENNReal.ofReal_pow hr0, ← pow_mul, ← pow_add]
    congr 2
    ring
  simp_rw [w220495]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun s => mul_nonneg (pow_nonneg hr0 _) (pow_nonneg (pow_nonneg hr0 _) s))
    hsum.summable, hsum.tsum_eq]
  apply ENNReal.ofReal_le_ofReal
  have w613851 : Real.exp (-1 / (T * p ^ m)) ^ (D * p ^ m + (a + 1) * (i * p ^ m)) =
      Real.exp (-D / T) * Real.exp (-i / T) ^ (a + 1) := by
    rw [w323239, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have hinv : (1 - Real.exp (-1 / (T * p ^ m)) ^ (a + 1))⁻¹ ≤ T * p ^ m / ((a : ℝ) + 1) + 1 := by
    have hx : 0 < ((a : ℝ) + 1) / (T * p ^ m) := div_pos (by positivity) w217079
    have h := w010759 hx
    rw [one_div_div] at h
    rw [w323239]
    convert h using 4
    push_cast
    ring
  calc Real.exp (-1 / (T * p ^ m)) ^ (D * p ^ m + (a + 1) * (i * p ^ m)) *
        (1 - Real.exp (-1 / (T * p ^ m)) ^ (a + 1))⁻¹
      ≤ Real.exp (-1 / (T * p ^ m)) ^ (D * p ^ m + (a + 1) * (i * p ^ m)) * (T * p ^ m / ((a : ℝ) + 1) + 1) :=
        mul_le_mul_of_nonneg_left hinv (pow_nonneg hr0 _)
    _ = _ := by rw [w613851]; ring

private lemma w471289 (p m D i : ℕ) {T : ℝ} (hT : 0 < T) (hp : 1 ≤ p) (hi : 1 ≤ i) :
    ∑' a : ℕ, ENNReal.ofReal (Real.exp (-D / T) * (T * p ^ m * (Real.exp (-i / T) ^ (a + 1) / (a + 1)) +
        Real.exp (-i / T) ^ (a + 1))) ≤
      ENNReal.ofReal (p ^ m * Real.exp (-D / T) * (-T * Real.log (1 - Real.exp (-i / T)) + T / i)) := by
  have hi' : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  have w076856 : 0 ≤ Real.exp (-D / T) := (Real.exp_pos _).le
  have hw0 : 0 ≤ Real.exp (-i / T) := (Real.exp_pos _).le
  have hw1 : Real.exp (-i / T) < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hi') hT)
  have w527694 : (0 : ℝ) ≤ (p : ℝ) ^ m := pow_nonneg (Nat.cast_nonneg p) m
  have habs : |Real.exp (-i / T)| < 1 := by rwa [abs_of_nonneg hw0]
  have hs := (((Real.hasSum_pow_div_log_of_abs_lt_one habs).mul_left (T * p ^ m)).add
    ((hasSum_geometric_of_lt_one hw0 hw1).mul_left (Real.exp (-i / T)))).mul_left (Real.exp (-D / T))
  have hs' : HasSum (fun a : ℕ => Real.exp (-D / T) * (T * p ^ m * (Real.exp (-i / T) ^ (a + 1) / (a + 1)) +
      Real.exp (-i / T) ^ (a + 1))) (Real.exp (-D / T) * (T * p ^ m * -Real.log (1 - Real.exp (-i / T)) +
        Real.exp (-i / T) * (1 - Real.exp (-i / T))⁻¹)) := by
    convert hs using 1
    funext a
    ring
  have hnn : ∀ a : ℕ, 0 ≤ Real.exp (-D / T) * (T * p ^ m * (Real.exp (-i / T) ^ (a + 1) / (a + 1)) +
      Real.exp (-i / T) ^ (a + 1)) := fun a =>
    mul_nonneg w076856 (add_nonneg (mul_nonneg (mul_nonneg hT.le w527694)
      (div_nonneg (pow_nonneg hw0 _) (by positivity))) (pow_nonneg hw0 _))
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs'.summable, hs'.tsum_eq]
  apply ENNReal.ofReal_le_ofReal
  have h1 : Real.exp (-i / T) * (1 - Real.exp (-i / T))⁻¹ ≤ T / i := w254526 hT hi'
  have h2 : T / i ≤ p ^ m * (T / i) :=
    le_mul_of_one_le_left (div_nonneg hT.le hi'.le) (one_le_pow₀ (by exact_mod_cast hp))
  calc Real.exp (-D / T) * (T * p ^ m * -Real.log (1 - Real.exp (-i / T)) +
        Real.exp (-i / T) * (1 - Real.exp (-i / T))⁻¹)
      = Real.exp (-D / T) * (T * p ^ m * -Real.log (1 - Real.exp (-i / T))) +
        Real.exp (-D / T) * (Real.exp (-i / T) * (1 - Real.exp (-i / T))⁻¹) := by ring
    _ ≤ Real.exp (-D / T) * (T * p ^ m * -Real.log (1 - Real.exp (-i / T))) +
        Real.exp (-D / T) * (p ^ m * (T / i)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (h1.trans h2) w076856)
    _ = _ := by ring

theorem w170845 : w305050 := by
  intro tail p m D i T hp hT hm hi
  have hp0 : 0 < p := by omega
  rw [ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_prod']
  calc _ ≤ ∑' a : ℕ, ∑' s : ℕ, (m : ℝ≥0∞) * v455516 p m T ^ (D * p ^ m + (a + 1) * (i * p ^ m + s)) *
          v333875 p m T :=
        ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun s => tail p m _ T hp hT hm
    _ = (m * v333875 p m T) * ∑' a : ℕ, ∑' s : ℕ, v455516 p m T ^ (D * p ^ m + (a + 1) * (i * p ^ m + s)) := by
        rw [← ENNReal.tsum_mul_left]
        congr 1
        funext a
        rw [← ENNReal.tsum_mul_left]
        congr 1
        funext s
        ring
    _ ≤ (m * v333875 p m T) * ∑' a : ℕ, ENNReal.ofReal (Real.exp (-D / T) *
          (T * p ^ m * (Real.exp (-i / T) ^ (a + 1) / (a + 1)) + Real.exp (-i / T) ^ (a + 1))) :=
        mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun a => w070854 p m D i a hT hp0)
    _ ≤ (m * v333875 p m T) *
          ENNReal.ofReal (p ^ m * Real.exp (-D / T) * (-T * Real.log (1 - Real.exp (-i / T)) + T / i)) :=
        mul_le_mul' le_rfl (w471289 p m D i hT (by omega) hi)
    _ = _ := by
        rw [w562433, show (p : ℝ) ^ m * (m * Real.exp (-D / T) * (-T * Real.log (1 - Real.exp (-i / T)) + T / i)) =
          m * (p ^ m * Real.exp (-D / T) * (-T * Real.log (1 - Real.exp (-i / T)) + T / i)) by ring,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        ring

end w439130.w286904
