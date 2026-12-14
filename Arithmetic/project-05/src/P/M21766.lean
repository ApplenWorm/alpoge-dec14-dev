module
public import P.M29757

@[expose] public section

namespace w387988

open w351061

private theorem w910190 (w062432 : w443720) {a b c : ℤ} (habc : a + b + c = 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Int.gcd a b * w325333 (a / Int.gcd a b * (b / Int.gcd a b) * (c / Int.gcd a b)) ≤
      w856042 (a.natAbs * b.natAbs) * c.natAbs := by
  obtain ⟨hmul, -, hle, hdvd⟩ := w062432
  have hga : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left a b
  have hgb : (Int.gcd a b : ℤ) ∣ b := Int.gcd_dvd_right a b
  have w783857 : (Int.gcd a b : ℤ) ∣ c := by
    rw [show c = -(a + b) by linarith]
    exact (dvd_add hga hgb).neg_right
  have habs : ∀ d : ℤ, (Int.gcd a b : ℤ) ∣ d →
      d.natAbs = Int.gcd a b * (d / Int.gcd a b).natAbs := fun d hd => by
    conv_lhs => rw [← Int.mul_ediv_cancel' hd]
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have hw : 0 < (c / Int.gcd a b).natAbs := by
    refine Int.natAbs_pos.mpr fun h => hc ?_
    rw [← Int.mul_ediv_cancel' w783857, h, mul_zero]
  have hab : a.natAbs * b.natAbs ≠ 0 := by positivity
  rw [w325333, Int.natAbs_mul, Int.natAbs_mul, habs c w783857]
  calc Int.gcd a b * w856042 ((a / Int.gcd a b).natAbs * (b / Int.gcd a b).natAbs *
          (c / Int.gcd a b).natAbs)
      ≤ Int.gcd a b * (w856042 (a.natAbs * b.natAbs) * (c / Int.gcd a b).natAbs) := by
        refine Nat.mul_le_mul_left _ ((hmul _ _).trans (Nat.mul_le_mul (hdvd _ _ ?_ hab)
          (hle _ hw)))
        rw [habs a hga, habs b hgb]
        exact mul_dvd_mul (Dvd.intro_left _ rfl) (Dvd.intro_left _ rfl)
    _ = w856042 (a.natAbs * b.natAbs) * (Int.gcd a b * (c / Int.gcd a b).natAbs) := by ring

private theorem w197080 (w062432 : w443720) {A B x y : ℤ} {m n : ℕ} (hx : x ≠ 0)
    (hy : y ≠ 0) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    w856042 ((A * x ^ m).natAbs * (B * y ^ n).natAbs) ≤ w325333 (A * B) * x.natAbs * y.natAbs := by
  obtain ⟨hmul, w462571, hle, -⟩ := w062432
  have h : (A * x ^ m).natAbs * (B * y ^ n).natAbs =
      (A * B).natAbs * x.natAbs ^ m * y.natAbs ^ n := by
    simp only [Int.natAbs_mul, Int.natAbs_pow]
    ring
  rw [h]
  calc w856042 ((A * B).natAbs * x.natAbs ^ m * y.natAbs ^ n)
      ≤ w856042 ((A * B).natAbs) * w856042 (x.natAbs ^ m) * w856042 (y.natAbs ^ n) :=
        (hmul _ _).trans (Nat.mul_le_mul_right _ (hmul _ _))
    _ ≤ w325333 (A * B) * x.natAbs * y.natAbs := by
        rw [w462571 _ _ hm, w462571 _ _ hn]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (hle _ (Int.natAbs_pos.mpr hx)))
          (hle _ (Int.natAbs_pos.mpr hy))

private theorem w530683 {x : ℤ} {m : ℕ} {ε M : ℝ} (hε : 0 < ε) (hm : 1 ≤ m)
    (h : (x.natAbs : ℝ) ^ m ≤ M) :
    (x.natAbs : ℝ) ^ (1 + ε) ≤ M ^ ((1 : ℝ) / m * (1 + ε)) := by
  have hx : (x.natAbs : ℝ) ≤ M ^ ((1 : ℝ) / m) := by
    calc (x.natAbs : ℝ) = ((x.natAbs : ℝ) ^ m) ^ ((m : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by positivity) (by omega)).symm
      _ ≤ M ^ ((1 : ℝ) / m) := by
          rw [one_div]
          exact Real.rpow_le_rpow (by positivity) h (by positivity)
  rw [Real.rpow_mul ((pow_nonneg (Nat.cast_nonneg _) m).trans h)]
  exact Real.rpow_le_rpow (by positivity) hx (by linarith)

theorem w180063 : w269556 := by
  intro w062432 ε K hε hcf A B x y m n hA hB hx hy hm hn hk
  have ha : A * x ^ m ≠ 0 := mul_ne_zero hA (pow_ne_zero _ hx)
  have hb : -(B * y ^ n) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hB (pow_ne_zero _ hy))
  have hc : -(A * x ^ m - B * y ^ n) ≠ 0 := neg_ne_zero.mpr hk
  have hsum : A * x ^ m + -(B * y ^ n) + -(A * x ^ m - B * y ^ n) = 0 := by ring
  have hbound := hcf _ _ _ hsum ha hb hc
  have w564680 := w910190 w062432 hsum ha hb hc
  rw [Int.natAbs_neg, Int.natAbs_neg] at w564680
  replace w564680 := w564680.trans (Nat.mul_le_mul_right _
    (w197080 (A := A) (B := B) w062432 hx hy hm hn))
  set g := Int.gcd (A * x ^ m) (-(B * y ^ n))
  set ρ := w325333 (A * x ^ m / g * (-(B * y ^ n) / g) * (-(A * x ^ m - B * y ^ n) / g))
  set M := max |(A : ℝ) * (x : ℝ) ^ m| |(B : ℝ) * (y : ℝ) ^ n|
  have w931902 : 0 < M := lt_max_of_lt_left (abs_pos.mpr (by exact_mod_cast ha))
  have hM : M ≤ K * g * (ρ : ℝ) ^ (1 + ε) := by
    refine le_trans ?_ hbound
    push_cast
    simp only [abs_neg]
    exact max_le_max le_rfl (le_max_left _ _)
  have hg : (1 : ℝ) ≤ g := by exact_mod_cast Int.gcd_pos_of_ne_zero_left _ ha
  have hK : 0 ≤ K := by
    by_contra hK
    have : K * g * (ρ : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
        (by positivity)
    linarith
  have w701211 (z C : ℤ) (j : ℕ) (hC : C ≠ 0) (hj : |(C : ℝ) * (z : ℝ) ^ j| ≤ M) :
      (z.natAbs : ℝ) ^ j ≤ M := by
    refine le_trans ?_ hj
    rw [abs_mul, abs_pow, Nat.cast_natAbs, Int.cast_abs]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast Int.one_le_abs hC)
  have w755455 := w530683 hε hm (w701211 x A m hA (le_max_left _ _))
  have w167360 := w530683 hε hn (w701211 y B n hB (le_max_right _ _))
  set R : ℝ := (w325333 (A * B) : ℝ) * |((A * x ^ m - B * y ^ n : ℤ) : ℝ)|
  have hR : 0 ≤ R := by positivity
  have w206356 : (g : ℝ) * ρ ≤ R * ((x.natAbs : ℝ) * y.natAbs) := by
    calc (g : ℝ) * ρ ≤ ((w325333 (A * B) * x.natAbs * y.natAbs *
          (A * x ^ m - B * y ^ n).natAbs : ℕ) : ℝ) := by exact_mod_cast w564680
      _ = _ := by
          push_cast [R, Nat.cast_natAbs, Int.cast_abs]
          ring
  have w137697 : M ≤ K * R ^ (1 + ε) * M ^ ((1 + ε) * ((1 : ℝ) / m + 1 / n)) := by
    calc M ≤ K * g * (ρ : ℝ) ^ (1 + ε) := hM
      _ ≤ K * ((g : ℝ) * ρ) ^ (1 + ε) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← mul_assoc]
          gcongr
          exact Real.self_le_rpow_of_one_le hg (by linarith)
      _ ≤ K * (R * ((x.natAbs : ℝ) * y.natAbs)) ^ (1 + ε) := by gcongr
      _ ≤ K * R ^ (1 + ε) * (M ^ ((1 : ℝ) / m * (1 + ε)) * M ^ ((1 : ℝ) / n * (1 + ε))) := by
          rw [Real.mul_rpow hR (by positivity), ← mul_assoc]
          gcongr
          rw [Real.mul_rpow (by positivity) (by positivity)]
          exact mul_le_mul w755455 w167360 (by positivity) (by positivity)
      _ = K * R ^ (1 + ε) * M ^ ((1 + ε) * ((1 : ℝ) / m + 1 / n)) := by
          rw [← Real.rpow_add w931902]
          ring_nf
  rw [Real.rpow_sub w931902, Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos w931902 _)]
  exact w137697

end w387988
