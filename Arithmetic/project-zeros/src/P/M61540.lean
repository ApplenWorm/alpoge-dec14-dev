module
public import P.M98563

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w148757.w361931

private theorem w924952 {c w364621 : ℕ} {Θ T h Y η x p : ℝ} {n M : ℕ}
    (hx : 100 ≤ x) (h1 : x ≤ Θ) (hP : Θ ≤ x ^ p) (w351557 : p * c ≤ w364621) (hT : x ^ w364621 ≤ T)
    (hM : (M : ℝ) ≤ Θ) (hη : η⁻¹ ≤ Θ) (w458178 : 0 < η) (w932457 : η ≤ x ^ (-(4 : ℝ)))
    (w981415 : n * Real.log Y ≤ Θ) (w646872 : Real.log (h * T) ≤ Θ) (hn : 2 ≤ n) :
    w692662 c Θ T h Y η n M := by
  have hx0 : 0 ≤ x := by linarith
  refine ⟨by linarith, ?_, hM, hη, w981415, w646872, w458178, ?_, hn⟩
  · calc Θ ^ c ≤ (x ^ p) ^ c := pow_le_pow_left₀ (by linarith) hP c
      _ = x ^ (p * c) := by rw [Real.rpow_mul hx0, Real.rpow_natCast]
      _ ≤ x ^ (w364621 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) w351557
      _ = x ^ w364621 := Real.rpow_natCast x w364621
      _ ≤ T := hT
  · have h4 : x ^ (-(4 : ℝ)) = (x ^ 4)⁻¹ := by
      rw [Real.rpow_neg hx0, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have w501123 : (100 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx 4
    rw [h4] at w932457
    calc η ≤ (x ^ 4)⁻¹ := w932457
      _ ≤ ((100 : ℝ) ^ 4)⁻¹ := inv_anti₀ (by norm_num) w501123
      _ ≤ 1 / 10000 := by norm_num

set_option maxHeartbeats 400000 in
theorem v543035 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ w329369 : ℕ, ∀ w364621 : ℕ, w329369 ≤ w364621 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), w535905 C cp ϑ A₁ a x η n m L side →
    ∀ (w201609 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (w700772 w938284 w172159 w750103 : ℝ),
    w755983 C cp A₁ a x η n m side w201609 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ w700772 w938284 w172159 w750103 →
    ∀ (T h Y E ρ o ε U δ : ℝ), w071001 w364621 B x a n T h Y E ρ o ε U δ →
      (w692662 c w700772 T h Y η n (L * (m + 1))) ∧
      (w692662 c w938284 T h Y η n (L * (r + 1) * N₀ * κ)) ∧
      (w692662 c w172159 T h Y η n (L * (r + 1) * N₀ * κ * (r + 1))) ∧
      (w692662 c w750103 T h Y η n (L * (r + 1) * N₀ * κ * N' * (r + 1))) := by
  intro C cp ϑ A₁ a c
  refine ⟨⌈w656684 C A₁ a * c⌉₊ + 1, fun w364621 w351557 B => ?_⟩
  by_cases w370961 : 0 < ϑ
  swap
  · exact ⟨0, fun x _ η n m L side h0 => absurd h0.w879527 w370961⟩
  obtain ⟨x₁, hx₁⟩ := w560592 C cp ϑ A₁ a
  obtain ⟨x₂, hx₂⟩ := w624152 (|B| + 2) ϑ w370961
  refine ⟨max (max x₁ x₂) 100, ?_⟩
  intro x hx η n m L side h0 w201609 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ w700772 w938284 w172159 w750103 hw T h Y E ρ o ε U δ hW
  have hx1 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have w117650 : 100 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 ≤ x := by linarith
  have w132172 : 1 ≤ x := by linarith
  obtain ⟨f1, w885901, w881285, w935022, w786323, -, -, -, -, -, -, -, w060998, -, w585444, fr, -, -, -, -⟩ :=
    hx₁ x hx1 η n m L side h0 w201609 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ w700772 w938284 w172159 w750103 hw
  obtain ⟨w568345, w988597, w040335⟩ := hx₂ x hx2
  have w699954 : w656684 C A₁ a * c ≤ w364621 := by
    have h1 : w656684 C A₁ a * c ≤ (⌈w656684 C A₁ a * c⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈w656684 C A₁ a * c⌉₊ : ℝ) ≤ w364621 := by exact_mod_cast le_trans (Nat.le_succ _) w351557
    linarith
  have w277977 : (1 : ℝ) ≤ w364621 := by exact_mod_cast le_trans (Nat.le_add_left 1 _) w351557
  have w667311 : 2 ≤ Real.log x := by linarith [abs_nonneg B]
  have w308160 : 0 ≤ Real.log x := by linarith
  have hp1 : 1 ≤ x ^ (0.95 : ℝ) := Real.one_le_rpow w132172 (by norm_num)
  have w491648 : Real.log x ≤ Real.log x ^ 3 := by
    nlinarith [mul_nonneg w308160 (by nlinarith : (0 : ℝ) ≤ Real.log x ^ 2 - 1)]
  have w222776 : |B| * Real.log x ≤ (|B| + 2) * Real.log x ^ 3 := by
    calc |B| * Real.log x ≤ |B| * Real.log x ^ 3 := mul_le_mul_of_nonneg_left w491648 (abs_nonneg B)
      _ ≤ (|B| + 2) * Real.log x ^ 3 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < Real.log x) 3]
  have w937940 : x ^ (0.95 : ℝ) * (|B| * Real.log x) ≤ x := by
    calc x ^ (0.95 : ℝ) * (|B| * Real.log x) ≤ x ^ (0.95 : ℝ) * ((|B| + 2) * Real.log x ^ 3) :=
          mul_le_mul_of_nonneg_left w222776 (by linarith)
      _ = (|B| + 2) * x ^ (0.95 : ℝ) * Real.log x ^ 3 := by ring
      _ ≤ x := w040335
  have w434634 : |B| * Real.log x ≤ x :=
    le_trans (le_mul_of_one_le_left (mul_nonneg (abs_nonneg B) w308160) hp1) w937940
  have w808111 : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) w308160
  have w981415 : (n : ℝ) * Real.log Y ≤ x := by
    have w292837 : 0 ≤ Real.log Y := Real.log_nonneg hW.w005310
    have w108215 : Real.log Y ≤ |B| * Real.log x := le_trans hW.w771002 w808111
    exact le_trans (mul_le_mul h0.w804391 w108215 w292837 (Real.rpow_nonneg hx0 _)) w937940
  have w646872 : Real.log (h * T) ≤ x := by
    rcases le_or_gt (Real.log (h * T)) 0 with hneg | hpos
    · linarith
    · have h1 : Real.log (h * T) ≤ w364621 * Real.log (h * T) := le_mul_of_one_le_left hpos.le w277977
      linarith [hW.w275477]
  have w737398 : 0 < x ^ (-a) := Real.rpow_pos_of_pos (by linarith) _
  have w458178 : 0 < η := lt_of_lt_of_le w737398 h0.w835297
  have w198273 : η⁻¹ ≤ x ^ a := by
    have := inv_anti₀ w737398 h0.w835297
    rwa [Real.rpow_neg hx0, inv_inv] at this
  have hn2 : 2 ≤ n := by
    have w911673 : 1 ≤ Real.log x ^ 6 := one_le_pow₀ (by linarith)
    have h7 : 2 ≤ (|B| + 2) * Real.log x ^ 6 := by nlinarith [abs_nonneg B]
    have : (2 : ℝ) ≤ n := by linarith [h0.w917391]
    exact_mod_cast this
  have hr : (r : ℝ) + 1 ≤ x := by
    have : (r : ℝ) ≤ n := by exact_mod_cast (by omega : r ≤ n)
    linarith
  have hm : (m : ℝ) + 1 ≤ x := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h0.w206267
    linarith
  have w350689 : a + 1 ≤ v799560 a := by unfold v799560; linarith [le_max_left a 4]
  have w601993 : 6 ≤ v799560 a := by unfold v799560; linarith [le_max_right a 4]
  have w650868 : w700772 = x ^ v799560 a := by rw [hw.w234438]; rfl
  have w155282 : w938284 = w700772 ^ w219224 C A₁ := by rw [hw.w014974, hw.w234438]; rfl
  have w134156 : w172159 = w938284 ^ w219224 C A₁ := by rw [hw.w442499, hw.w014974]; rfl
  have hK : 2 * ⌈A₁⌉₊ + 28 ≤ w219224 C A₁ := by unfold w219224; omega
  have hK2 : 2 ≤ w219224 C A₁ := by unfold w219224; omega
  have w400369 : 100 ≤ w700772 := by linarith
  have w210513 : 0 ≤ w700772 := by linarith
  have w257817 : x ^ a ≤ w700772 := by
    rw [w650868]; exact Real.rpow_le_rpow_of_exponent_le w132172 (by linarith)
  have w223436 : x ^ a * x ≤ w700772 := by
    rw [w650868, ← Real.rpow_add_one (by linarith : x ≠ 0)]
    exact Real.rpow_le_rpow_of_exponent_le w132172 w350689
  have w595136 : (N₀ : ℝ) ≤ w700772 ^ 26 := by
    have hN : N₀ = ⌈w700772 ^ 25⌉₊ := by rw [hw.w026254, hw.w234438]; rfl
    have hlt := Nat.ceil_lt_add_one (pow_nonneg w210513 25)
    have hp : 1 ≤ w700772 ^ 25 := one_le_pow₀ (by linarith)
    have w715732 := mul_le_mul_of_nonneg_left w400369 (by linarith : (0 : ℝ) ≤ w700772 ^ 25)
    have w492433 : w700772 ^ 26 = w700772 ^ 25 * w700772 := pow_succ w700772 25
    rw [hN]
    linarith
  have hκ : (κ : ℝ) ≤ w700772 ^ (2 * ⌈A₁⌉₊ + 1) := by
    have hk : κ = ⌈(x ^ (-A₁))⁻¹ ^ 2⌉₊ := by rw [hw.w219194]; rfl
    have hinv : (x ^ (-A₁))⁻¹ = x ^ A₁ := by rw [Real.rpow_neg hx0, inv_inv]
    have w671926 : (0 : ℝ) ≤ ⌈A₁⌉₊ := Nat.cast_nonneg _
    have w539986 : A₁ ≤ ⌈A₁⌉₊ := Nat.le_ceil A₁
    have hy1 : 1 ≤ x ^ A₁ := Real.one_le_rpow w132172 (by linarith [h0.w042738])
    have hy : x ^ A₁ ≤ w700772 ^ ⌈A₁⌉₊ := by
      calc x ^ A₁ ≤ x ^ (v799560 a * ⌈A₁⌉₊) :=
            Real.rpow_le_rpow_of_exponent_le w132172
              (by linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ v799560 a - 1) w671926,
                (by ring : v799560 a * ⌈A₁⌉₊ = (v799560 a - 1) * ⌈A₁⌉₊ + ⌈A₁⌉₊)])
        _ = (x ^ v799560 a) ^ ⌈A₁⌉₊ := by rw [Real.rpow_mul hx0, Real.rpow_natCast]
        _ = w700772 ^ ⌈A₁⌉₊ := by rw [w650868]
    have hy2 : (x ^ A₁) ^ 2 ≤ (w700772 ^ ⌈A₁⌉₊) ^ 2 := pow_le_pow_left₀ (by linarith) hy 2
    have hlt := Nat.ceil_lt_add_one (pow_nonneg (inv_nonneg.2 (Real.rpow_nonneg hx0 (-A₁))) 2)
    rw [← hk, hinv] at hlt
    have hP0 : 0 ≤ (w700772 ^ ⌈A₁⌉₊) ^ 2 := by positivity
    have w715732 := mul_le_mul_of_nonneg_left w400369 hP0
    have w482431 : 1 ≤ (x ^ A₁) ^ 2 := one_le_pow₀ hy1
    have e : w700772 ^ (2 * ⌈A₁⌉₊ + 1) = (w700772 ^ ⌈A₁⌉₊) ^ 2 * w700772 := by
      rw [pow_succ, mul_comm 2 ⌈A₁⌉₊, pow_mul]
    linarith
  have hLr : (L : ℝ) * (r + 1) ≤ w700772 :=
    le_trans (mul_le_mul h0.w455080 hr (by positivity) (Real.rpow_nonneg hx0 _)) w223436
  have hM2 : (L : ℝ) * (r + 1) * N₀ * κ ≤ w938284 := by
    calc (L : ℝ) * (r + 1) * N₀ * κ ≤ w700772 * w700772 ^ 26 * w700772 ^ (2 * ⌈A₁⌉₊ + 1) :=
          mul_le_mul (mul_le_mul hLr w595136 (by positivity) w210513) hκ (by positivity)
            (mul_nonneg w210513 (pow_nonneg w210513 _))
      _ = w700772 ^ (2 * ⌈A₁⌉₊ + 28) := by ring
      _ ≤ w700772 ^ w219224 C A₁ := pow_le_pow_right₀ (by linarith) hK
      _ = w938284 := w155282.symm
  have w758833 : 1 ≤ w938284 := by linarith
  have hM3 : (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) ≤ w172159 := by
    calc (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) ≤ w938284 * w938284 :=
          mul_le_mul hM2 (hr.trans (f1.trans w885901)) (by positivity) (by linarith)
      _ = w938284 ^ 2 := by ring
      _ ≤ w938284 ^ w219224 C A₁ := pow_le_pow_right₀ w758833 hK2
      _ = w172159 := w134156.symm
  have hP : w750103 ≤ x ^ w656684 C A₁ a := w786323
  have w289208 : η⁻¹ ≤ w700772 := w198273.trans w257817
  have w108158 : x ≤ w938284 := f1.trans w885901
  have hx3 : x ≤ w172159 := w108158.trans w881285
  have w501123 : x ≤ w750103 := hx3.trans w935022
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine w924952 w117650 f1 (w885901.trans (w881285.trans (w935022.trans hP))) w699954 hW.w487912 ?_ w289208 w458178
      h0.w551512 (w981415.trans f1) (w646872.trans f1) hn2
    push_cast
    exact le_trans (mul_le_mul h0.w455080 hm (by positivity) (Real.rpow_nonneg hx0 _)) w223436
  · exact w924952 w117650 w108158 (w881285.trans (w935022.trans hP)) w699954 hW.w487912 (by exact_mod_cast hM2)
      (w289208.trans w885901) w458178 h0.w551512 (w981415.trans w108158) (w646872.trans w108158) hn2
  · exact w924952 w117650 hx3 (w935022.trans hP) w699954 hW.w487912 (by exact_mod_cast hM3)
      (w289208.trans (w885901.trans w881285)) w458178 h0.w551512 (w981415.trans hx3) (w646872.trans hx3) hn2
  · exact w924952 w117650 w501123 hP w699954 hW.w487912 w060998
      (w289208.trans (w885901.trans (w881285.trans w935022))) w458178 h0.w551512 (w981415.trans w501123) (w646872.trans w501123) hn2

end w920300.v599355.w148757.w361931
