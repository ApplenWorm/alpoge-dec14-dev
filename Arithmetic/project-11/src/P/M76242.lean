import P.M82031

open scoped ENNReal

namespace w439130.w286904

private theorem w667623 {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) * (1 - Real.exp (-x))⁻¹ ≤ 1 / x := by
  have hpos : 0 < 1 - Real.exp (-x) := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx))
  have hle : (x + 1) * Real.exp (-x) ≤ 1 := by
    calc (x + 1) * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [← div_eq_mul_inv, div_le_div_iff₀ hpos hx]
  linarith

private theorem w010759 {x : ℝ} (hx : 0 < x) :
    (1 - Real.exp (-x))⁻¹ ≤ 1 / x + 1 := by
  have hpos : 0 < 1 - Real.exp (-x) := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx))
  have h : (1 - Real.exp (-x))⁻¹ = Real.exp (-x) * (1 - Real.exp (-x))⁻¹ + 1 := by
    field_simp
    ring
  rw [h]
  exact add_le_add (w667623 hx) le_rfl

private theorem w409033 (t : ℝ) (n : ℕ) :
    Real.exp (-1 / t) ^ n = Real.exp (-(n : ℝ) / t) := by
  rw [← Real.exp_nat_mul]; congr 1; ring

private theorem w316933 (p m D i a : ℕ) {T : ℝ} (hT : 0 < T) (hp : 0 < p) :
    ∑' s : ℕ, v455516 p m T ^ (D * p ^ m + (a + 1) * (i * p ^ m + s)) ≤
      ENNReal.ofReal (Real.exp (-D / T) *
        (T * p ^ m * (Real.exp (-i / T) ^ (a + 1) / (a + 1)) + Real.exp (-i / T) ^ (a + 1))) := by
  set y := Real.exp (-1 / (T * p ^ m)) with hy
  have w527694 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 hp) m
  have w342869 : 0 < T * (p : ℝ) ^ m := mul_pos hT w527694
  have hy0 : 0 ≤ y := (Real.exp_pos _).le
  have hy1 : y ^ (a + 1) < 1 := by
    rw [hy, w409033]
    exact Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by push_cast; linarith) w342869)
  have hsum := (hasSum_geometric_of_lt_one (pow_nonneg hy0 (a + 1)) hy1).mul_left
    (y ^ (D * p ^ m + (a + 1) * (i * p ^ m)))
  have w220495 : ∀ s : ℕ, v455516 p m T ^ (D * p ^ m + (a + 1) * (i * p ^ m + s)) =
      ENNReal.ofReal (y ^ (D * p ^ m + (a + 1) * (i * p ^ m)) * (y ^ (a + 1)) ^ s) := by
    intro s
    rw [show v455516 p m T = ENNReal.ofReal y from rfl, ← ENNReal.ofReal_pow hy0, ← pow_mul,
      ← pow_add]
    congr 2
    ring
  simp_rw [w220495]
  rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun s => mul_nonneg (pow_nonneg hy0 _) (pow_nonneg (pow_nonneg hy0 _) s)) hsum.summable,
    hsum.tsum_eq]
  apply ENNReal.ofReal_le_ofReal
  have w623877 : y ^ (D * p ^ m + (a + 1) * (i * p ^ m)) =
      Real.exp (-D / T) * Real.exp (-i / T) ^ (a + 1) := by
    rw [hy, w409033, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have hinv : (1 - y ^ (a + 1))⁻¹ ≤ T * p ^ m / ((a : ℝ) + 1) + 1 := by
    have hx : 0 < ((a : ℝ) + 1) / (T * p ^ m) := div_pos (by positivity) w342869
    have h := w010759 hx
    rw [one_div_div] at h
    rw [hy, w409033]
    convert h using 4
    push_cast
    ring
  calc y ^ (D * p ^ m + (a + 1) * (i * p ^ m)) * (1 - y ^ (a + 1))⁻¹
      ≤ y ^ (D * p ^ m + (a + 1) * (i * p ^ m)) * (T * p ^ m / ((a : ℝ) + 1) + 1) :=
        mul_le_mul_of_nonneg_left hinv (pow_nonneg hy0 _)
    _ = _ := by rw [w623877]; ring

private theorem w119165 (p m D i : ℕ) {T : ℝ} (hT : 0 < T) (hp : 1 ≤ p)
    (hi : 1 ≤ i) :
    ∑' a : ℕ, ENNReal.ofReal (Real.exp (-D / T) *
        (T * p ^ m * (Real.exp (-i / T) ^ (a + 1) / (a + 1)) + Real.exp (-i / T) ^ (a + 1))) ≤
      ENNReal.ofReal
        (p ^ m * Real.exp (-D / T) * (-T * Real.log (1 - Real.exp (-i / T)) + T / i)) := by
  have hi' : (0 : ℝ) < i := Nat.cast_pos.2 hi
  have w969259 : Real.exp (-i / T) * (1 - Real.exp (-i / T))⁻¹ ≤ T / i := by
    rw [neg_div]
    exact (w667623 (div_pos hi' hT)).trans_eq (one_div_div _ _)
  set w := Real.exp (-i / T)
  set E := Real.exp (-D / T)
  have w076856 : 0 ≤ E := (Real.exp_pos _).le
  have hw0 : 0 ≤ w := (Real.exp_pos _).le
  have hw1 : w < 1 := Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (neg_lt_zero.2 hi') hT)
  have w527694 : (0 : ℝ) ≤ (p : ℝ) ^ m := pow_nonneg (Nat.cast_nonneg p) m
  have habs : |w| < 1 := by rwa [abs_of_nonneg hw0]
  have hs := (((Real.hasSum_pow_div_log_of_abs_lt_one habs).mul_left (T * p ^ m)).add
    ((hasSum_geometric_of_lt_one hw0 hw1).mul_left w)).mul_left E
  have hs' : HasSum (fun a : ℕ => E * (T * p ^ m * (w ^ (a + 1) / (a + 1)) + w ^ (a + 1)))
      (E * (T * p ^ m * -Real.log (1 - w) + w * (1 - w)⁻¹)) := by
    convert hs using 1
    funext a
    ring
  have w201631 : ∀ a : ℕ, 0 ≤ E * (T * p ^ m * (w ^ (a + 1) / (a + 1)) + w ^ (a + 1)) :=
    fun a => mul_nonneg w076856 (add_nonneg (mul_nonneg (mul_nonneg hT.le w527694)
      (div_nonneg (pow_nonneg hw0 _) (by positivity))) (pow_nonneg hw0 _))
  rw [← ENNReal.ofReal_tsum_of_nonneg w201631 hs'.summable, hs'.tsum_eq]
  apply ENNReal.ofReal_le_ofReal
  have hle : T / i ≤ p ^ m * (T / i) :=
    le_mul_of_one_le_left (div_nonneg hT.le hi'.le) (one_le_pow₀ (by exact_mod_cast hp))
  calc E * (T * p ^ m * -Real.log (1 - w) + w * (1 - w)⁻¹)
      = E * (T * p ^ m * -Real.log (1 - w)) + E * (w * (1 - w)⁻¹) := by ring
    _ ≤ E * (T * p ^ m * -Real.log (1 - w)) + E * (p ^ m * (T / i)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (w969259.trans hle) w076856)
    _ = _ := by ring

theorem w170845 : w305050 := by
  intro tail p m D i T hp hT hm hi
  have hp0 : 0 < p := by omega
  rw [ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_prod']
  have w128125 : ENNReal.ofReal (p ^ m * w562433 m D i T) = m * ENNReal.ofReal
      (p ^ m * Real.exp (-D / T) * (-T * Real.log (1 - Real.exp (-i / T)) + T / i)) := by
    rw [w562433, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  calc _ ≤ ∑' a : ℕ, ∑' s : ℕ,
          (m : ℝ≥0∞) * v455516 p m T ^ (D * p ^ m + (a + 1) * (i * p ^ m + s)) * v333875 p m T :=
        ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun s => tail p m _ T hp hT hm
    _ = (m * v333875 p m T) *
          ∑' a : ℕ, ∑' s : ℕ, v455516 p m T ^ (D * p ^ m + (a + 1) * (i * p ^ m + s)) := by
        rw [← ENNReal.tsum_mul_left]
        congr 1
        funext a
        rw [← ENNReal.tsum_mul_left]
        congr 1
        funext s
        ring
    _ ≤ (m * v333875 p m T) * ∑' a : ℕ, ENNReal.ofReal (Real.exp (-D / T) *
          (T * p ^ m * (Real.exp (-i / T) ^ (a + 1) / (a + 1)) + Real.exp (-i / T) ^ (a + 1))) :=
        mul_le_mul' le_rfl
          (ENNReal.tsum_le_tsum fun a => w316933 p m D i a hT hp0)
    _ ≤ (m * v333875 p m T) * ENNReal.ofReal
          (p ^ m * Real.exp (-D / T) * (-T * Real.log (1 - Real.exp (-i / T)) + T / i)) :=
        mul_le_mul' le_rfl (w119165 p m D i hT (by omega) hi)
    _ = _ := by rw [w128125]; ring

end w439130.w286904
