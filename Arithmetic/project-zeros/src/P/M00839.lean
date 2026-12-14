module
public import P.M98563

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w148757.w361931

private theorem w572172 {y a b c d o : ℝ} (hy0 : 0 < y) (hy : y ≤ 1 / 100) (ha0 : 0 ≤ a)
    (ha : a * y ≤ 1) (w055743 : 0 ≤ b) (hb : b * y ≤ 1) (hc0 : 0 ≤ c) (hc : c * y ≤ 1) (w579870 : 0 ≤ d)
    (hd : d * y ≤ 1) (ho : o ≤ y ^ 140) :
    a * o + y ^ 180 ≤ y ^ 120 ∧
    b * (a * o + y ^ 180) + y ^ 180 ≤ y ^ 120 / 2 ∧
    c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) ≤ y ^ 120 ∧
    10 * d * (c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) + y ^ 180) ≤ y ^ 130 := by
  have hy1 : y ≤ 1 := by linarith
  have hp : ∀ m n : ℕ, m ≤ n → y ^ n ≤ y ^ m := fun m n h => pow_le_pow_of_le_one hy0.le hy1 h
  have hpos : ∀ n : ℕ, 0 ≤ y ^ n := fun n => pow_nonneg hy0.le n
  have w740289 : ∀ n : ℕ, 1 ≤ n → y ^ n ≤ 1 / 100 := fun n hn => (hp 1 n hn).trans (by rw [pow_one]; exact hy)
  have hK : a * o + y ^ 180 ≤ 2 * y ^ 139 := by
    have h1 : a * o ≤ y ^ 139 := by
      calc a * o ≤ a * y ^ 140 := mul_le_mul_of_nonneg_left ho ha0
        _ = (a * y) * y ^ 139 := by ring
        _ ≤ 1 * y ^ 139 := mul_le_mul_of_nonneg_right ha (hpos 139)
        _ = y ^ 139 := one_mul _
    have h2 := hp 139 180 (by norm_num)
    linarith
  have hU : b * (a * o + y ^ 180) + y ^ 180 ≤ 3 * y ^ 138 := by
    have h1 : b * (a * o + y ^ 180) ≤ 2 * y ^ 138 := by
      calc b * (a * o + y ^ 180) ≤ b * (2 * y ^ 139) := mul_le_mul_of_nonneg_left hK w055743
        _ = 2 * ((b * y) * y ^ 138) := by ring
        _ ≤ 2 * (1 * y ^ 138) := by
          have := mul_le_mul_of_nonneg_right hb (hpos 138)
          linarith
        _ = 2 * y ^ 138 := by ring
    have h2 := hp 138 180 (by norm_num)
    linarith
  have hS : c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) ≤ 5 * y ^ 137 := by
    have h2 := hp 138 180 (by norm_num)
    calc c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) ≤ c * (5 * y ^ 138) :=
          mul_le_mul_of_nonneg_left (by linarith) hc0
      _ = 5 * ((c * y) * y ^ 137) := by ring
      _ ≤ 5 * (1 * y ^ 137) := by
          have := mul_le_mul_of_nonneg_right hc (hpos 137)
          linarith
      _ = 5 * y ^ 137 := by ring
  have hF : 10 * d * (c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) + y ^ 180) ≤ 60 * y ^ 136 := by
    have h2 := hp 137 180 (by norm_num)
    calc 10 * d * (c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) + y ^ 180)
        ≤ 10 * d * (6 * y ^ 137) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 60 * ((d * y) * y ^ 136) := by ring
      _ ≤ 60 * (1 * y ^ 136) := by
          have := mul_le_mul_of_nonneg_right hd (hpos 136)
          linarith
      _ = 60 * y ^ 136 := by ring
  have w803125 : y ^ 139 = y ^ 19 * y ^ 120 := by ring
  have w430575 : y ^ 138 = y ^ 18 * y ^ 120 := by ring
  have w672676 : y ^ 137 = y ^ 17 * y ^ 120 := by ring
  have w727708 : y ^ 136 = y ^ 6 * y ^ 130 := by ring
  have w128720 := mul_le_mul_of_nonneg_right (w740289 19 (by norm_num)) (hpos 120)
  have w712216 := mul_le_mul_of_nonneg_right (w740289 18 (by norm_num)) (hpos 120)
  have w176784 := mul_le_mul_of_nonneg_right (w740289 17 (by norm_num)) (hpos 120)
  have w215507 := mul_le_mul_of_nonneg_right (w740289 6 (by norm_num)) (hpos 130)
  have w701930 := hpos 120
  have w510953 := hpos 130
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [w803125] at hK; linarith
  · rw [w430575] at hU; linarith
  · rw [w672676] at hS; linarith
  · rw [w727708] at hF; linarith

theorem w172741 : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ w329369 : ℕ, ∀ w364621 : ℕ, w329369 ≤ w364621 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), w535905 C cp ϑ A₁ a x η n m L side →
    ∀ (w201609 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (w700772 w938284 w172159 w750103 : ℝ),
    w755983 C cp A₁ a x η n m side w201609 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ w700772 w938284 w172159 w750103 →
    ∀ (T h Y E ρ o ε U δ : ℝ), w071001 w364621 B x a n T h Y E ρ o ε U δ →
      (w555039 N₀ κ T o ≤ T ^ (-(6 / 10 : ℝ))) ∧
      (w121314 C r N₀ κ T o ≤ T ^ (-(6 / 10 : ℝ)) / 2) ∧
      (w927073 C r N₀ κ N' T o ≤ T ^ (-(6 / 10 : ℝ))) ∧
      (10 * Real.sqrt N'' * (w927073 C r N₀ κ N' T o + T ^ (-(9 / 10 : ℝ))) ≤ T ^ (-(13 / 20 : ℝ))) := by
  intro C cp ϑ A₁ a c
  refine ⟨⌈100 * w656684 C A₁ a⌉₊ + 600, ?_⟩
  intro w364621 w351557 B
  obtain ⟨x₁, hx₁⟩ := w560592 C cp ϑ A₁ a
  refine ⟨max x₁ 100, ?_⟩
  intro x hx η n m L side h0 w201609 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ w700772 w938284 w172159 w750103 hw T h Y E ρ o ε U δ hW
  obtain ⟨-, h12, h23, w341115, w998519, w838202, -, -, -, -, hN', w862039, -, -, hnx, w492960, -, -, w660189, -⟩ :=
    hx₁ x (le_of_max_le_left hx) η n m L side h0 w201609 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ w700772 w938284 w172159 w750103 hw
  have w117650 : (100 : ℝ) ≤ x := le_of_max_le_right hx
  have hx1 : 1 ≤ x := by linarith
  have w678956 : (600 : ℝ) ≤ w364621 := by exact_mod_cast (show 600 ≤ w364621 by omega)
  have w261986 : 100 * w656684 C A₁ a ≤ w364621 :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈100 * w656684 C A₁ a⌉₊ ≤ w364621 by omega))
  have hT := hW.w487912
  have w857782 : 1 ≤ T := le_trans (one_le_pow₀ hx1) hT
  have w404670 : 0 ≤ T := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = T ^ (1 / 200 : ℝ) := ⟨_, rfl⟩
  have w281274 : 0 < s := by rw [hs]; exact Real.rpow_pos_of_pos (by linarith) _
  have hP : x ^ w656684 C A₁ a ≤ s ^ 2 := by
    have h1 := w072787 (s := 1 / 100) hT hx1 (by norm_num) (show w656684 C A₁ a ≤ w364621 * (1 / 100) by linarith)
    have h2 : s ^ 2 = T ^ (1 / 100 : ℝ) := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul w404670]; norm_num
    rw [h2]; exact h1
  have hxs : (100 : ℝ) ≤ s := by
    have h1 := w072787 (k := 1) (s := 1 / 200) hT hx1 (by norm_num) (by linarith)
    rw [Real.rpow_one] at h1
    rw [hs]; linarith
  have hx3 : x ^ 3 ≤ s := by
    have h1 := w072787 (k := ((3 : ℕ) : ℝ)) (s := 1 / 200) hT hx1 (by norm_num) (by push_cast; linarith)
    rw [Real.rpow_natCast] at h1
    rw [hs]; exact h1
  have key : ∀ u : ℝ, u ≤ s → u * s⁻¹ ≤ 1 := by
    intro u hu
    rw [← mul_inv_cancel₀ w281274.ne']
    exact mul_le_mul_of_nonneg_right hu (inv_nonneg.2 w281274.le)
  have hsq : ∀ v : ℝ, v ≤ s ^ 2 → Real.sqrt v ≤ s := fun v w573381 =>
    (Real.sqrt_le_sqrt w573381).trans_eq (Real.sqrt_sq w281274.le)
  have w835034 : ((N₀ : ℝ) * κ) ≤ s ^ 2 := by
    push_cast at w838202; linarith
  have w769186 : (N' : ℝ) ≤ s ^ 2 := by linarith
  have w466962 : (N'' : ℝ) ≤ s ^ 2 := by linarith
  have hrx : (r : ℝ) ≤ x := by
    have : ((2 * r : ℕ) : ℝ) ≤ n := by exact_mod_cast w492960
    push_cast at this
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith
  have w821773 := h0.w524779
  have hb : C * (r : ℝ) ^ 2 ≤ s := by
    have h1 : C * (r : ℝ) ^ 2 ≤ x * x ^ 2 :=
      mul_le_mul w660189 (pow_le_pow_left₀ (Nat.cast_nonneg r) hrx 2) (by positivity) (by linarith)
    have h2 : x * x ^ 2 = x ^ 3 := by ring
    linarith
  have w321856 : ∀ (k : ℕ) (q : ℝ), q = k / 200 → T ^ (-q) = s⁻¹ ^ k := by
    intro k q hq
    rw [hq, inv_pow, ← Real.rpow_natCast, hs, ← Real.rpow_mul w404670,
      show (1 / 200 : ℝ) * k = k / 200 by ring, Real.rpow_neg w404670]
  have w727708 := w321856 120 (6 / 10) (by norm_num)
  have w586233 := w321856 140 (7 / 10) (by norm_num)
  have w089285 := w321856 180 (9 / 10) (by norm_num)
  have w499652 := w321856 130 (13 / 20) (by norm_num)
  have ho := hW.w301840
  rw [w586233] at ho
  have hy : s⁻¹ ≤ 1 / 100 := by
    calc s⁻¹ = 1 / s := (one_div s).symm
      _ ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hxs
  simp only [w927073, w121314, w555039]
  rw [w727708, w089285, w499652]
  exact w572172 (inv_pos.2 w281274) hy (Real.sqrt_nonneg _) (key _ (hsq _ w835034))
    (mul_nonneg (by linarith) (by positivity)) (key _ hb) (Real.sqrt_nonneg _) (key _ (hsq _ w769186))
    (Real.sqrt_nonneg _) (key _ (hsq _ w466962)) ho

end w920300.v599355.w148757.w361931
