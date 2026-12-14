module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import P.M99748

@[expose] public section

noncomputable section

namespace w920300.v468098.v426013.w880347

theorem w433529 (Λ ϑ P : ℝ) (w370961 : 0 < ϑ) : ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    Λ ≤ x ∧ Λ ≤ Real.log x ∧ Λ ≤ x ^ ϑ ∧ P * Real.log x ^ 6 ≤ x ^ ϑ ∧
      P * Real.log x ^ 6 ≤ x ^ (1 / 2 : ℝ) := by
  have hlo : ∀ s : ℝ, 0 < s → ∀ᶠ x : ℝ in Filter.atTop, P * Real.log x ^ 6 ≤ x ^ s := by
    intro s hs
    have hc : (0 : ℝ) < 1 / (|P| + 1) := by positivity
    filter_upwards [(isLittleO_log_rpow_rpow_atTop (6 : ℝ) hs).bound hc, Filter.eventually_ge_atTop (1 : ℝ)]
      with x hx hx1
    have hL : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hxs : 0 ≤ x ^ s := Real.rpow_nonneg (by linarith) s
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL _), Real.norm_of_nonneg hxs] at hx
    have w911673 : Real.log x ^ (6 : ℝ) = Real.log x ^ (6 : ℕ) := by exact_mod_cast Real.rpow_natCast _ 6
    rw [w911673] at hx
    have hP : P * Real.log x ^ 6 ≤ |P| * Real.log x ^ 6 :=
      mul_le_mul_of_nonneg_right (le_abs_self P) (by positivity)
    have h2 : (|P| + 1) * Real.log x ^ 6 ≤ x ^ s := by
      have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ |P| + 1)
      rw [← mul_assoc, mul_one_div_cancel (by positivity : (|P| + 1 : ℝ) ≠ 0), one_mul] at this
      exact this
    nlinarith [pow_nonneg hL 6]
  have h := ((Filter.eventually_ge_atTop Λ).and (Real.tendsto_log_atTop.eventually_ge_atTop Λ)).and
    (((tendsto_rpow_atTop w370961).eventually_ge_atTop Λ).and ((hlo ϑ w370961).and (hlo (1 / 2) (by norm_num))))
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp h
  refine ⟨max x₀ 1, le_max_right _ _, fun x hx => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hx₀ x (le_trans (le_max_left _ _) hx)
  exact ⟨h1, h2, h3, h4, h5⟩

theorem w536193 {r n cg cS : ℕ} {T ℓ : ℝ} (hrn : r ≤ n) (hn : 10 ^ 4 ≤ (n : ℝ)) (hT : 100 ≤ T)
    (w529592 : Real.log T ≤ ℓ) (hcg : cg ≤ cS) (hch : (cS : ℝ) * ℓ ≤ n) :
    (r + 1) * Real.log 5 + cg * Real.log T ≤ (((6 * n : ℕ) : ℝ) - 1) * Real.log 2 := by
  have w356582 : Real.log 5 ≤ 1.64 := by
    have h1 : Real.log 5 = Real.log 4 + Real.log (5 / 4) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h3 : Real.log (5 / 4) ≤ 5 / 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith only [h1, h2, h3, Real.log_two_lt_d9]
  have w667311 := Real.log_two_gt_d9
  have w753805 : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have w890312 : (cg : ℝ) * Real.log T ≤ n := by
    have h0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith only [hT])
    have h2 : (cg : ℝ) ≤ cS := by exact_mod_cast hcg
    exact (mul_le_mul h2 w529592 h0 (Nat.cast_nonneg _)).trans hch
  have e1 : ((r : ℝ) + 1) * Real.log 5 ≤ ((n : ℝ) + 1) * 1.64 :=
    mul_le_mul (by linarith only [w753805]) w356582 (Real.log_nonneg (by norm_num)) (by positivity)
  have e2 : (6 * (n : ℝ) - 1) * 0.6931471803 ≤ (6 * (n : ℝ) - 1) * Real.log 2 :=
    mul_le_mul_of_nonneg_left w667311.le (by linarith only [hn])
  push_cast
  linarith only [e1, e2, w890312, hn]

theorem w069582 {x A a b Θ : ℝ} {w h₀ c N₂ N₃ N₄ : ℕ} (hx : 10 ^ 4 ≤ x) (hA : 0 ≤ A) (hΘ : Θ = x ^ b)
    (hb : 2 * A + 4 ≤ b) (hw : (w : ℝ) + 1 ≤ x ^ 2) (h2 : (2 : ℝ) ^ h₀ ≤ 2 * x ^ (2 * A + 2))
    (hc : (c : ℝ) ≤ x ^ |a|) (hN₂ : (N₂ : ℝ) ≤ 2 * Θ ^ 450) (hN₃ : (N₃ : ℝ) ≤ 2 * (Θ ^ 2100) ^ 300)
    (w563458 : (N₄ : ℝ) ≤ 2 * (Θ ^ 2100) ^ 700) :
    (((w + 1) * 2 ^ h₀ * (c * N₂ * N₃ * N₄) : ℕ) : ℝ) ≤ x ^ (|a| + 10 + b * 10 ^ 7) := by
  have hx0 : 0 < x := by linarith only [hx]
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hxr : ∀ p : ℝ, 0 ≤ x ^ p := fun p => Real.rpow_nonneg hx0.le p
  have w423507 : 0 ≤ Θ := hΘ ▸ hxr b
  have w472762 : 10 ^ 4 ≤ Θ := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hA, hb] : (1 : ℝ) ≤ b)
    rw [Real.rpow_one] at this; rw [hΘ]; linarith only [this, hx]
  have w650868 : 1 ≤ Θ := by linarith only [w472762]
  have h1 : x ^ 2 * x ^ (2 * A + 2) ≤ Θ := by
    rw [mul_comm (x ^ 2), ← Real.rpow_natCast x 2, ← Real.rpow_add hx0, hΘ]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith only [hb])
  have w716148 : 2 * x ^ 2 * (2 * x ^ (2 * A + 2)) ≤ Θ * Θ := by
    have e0 := mul_nonneg (sq_nonneg x) (hxr (2 * A + 2))
    nlinarith only [h1, e0, w472762]
  have hR : x ^ (|a| + 10 + b * 10 ^ 7) = x ^ (|a| + 10) * Θ ^ (10 ^ 7) := by
    rw [Real.rpow_add hx0, Real.rpow_mul hx0.le, ← hΘ]
    congr 1; exact_mod_cast Real.rpow_natCast Θ (10 ^ 7)
  rw [hR]
  push_cast
  have e1 : ((w : ℝ) + 1) * 2 ^ h₀ ≤ x ^ 2 * (2 * x ^ (2 * A + 2)) :=
    mul_le_mul hw h2 (by positivity) (by positivity)
  have e2 : (c : ℝ) * N₂ * N₃ * N₄ ≤
      x ^ |a| * (2 * Θ ^ 450) * (2 * (Θ ^ 2100) ^ 300) * (2 * (Θ ^ 2100) ^ 700) :=
    mul_le_mul (mul_le_mul (mul_le_mul hc hN₂ (by positivity) (hxr _)) hN₃ (by positivity)
      (mul_nonneg (hxr _) (by positivity))) w563458 (by positivity)
      (mul_nonneg (mul_nonneg (hxr _) (by positivity)) (by positivity))
  calc ((w : ℝ) + 1) * 2 ^ h₀ * (c * N₂ * N₃ * N₄)
      ≤ x ^ 2 * (2 * x ^ (2 * A + 2)) * (x ^ |a| * (2 * Θ ^ 450) * (2 * (Θ ^ 2100) ^ 300) *
        (2 * (Θ ^ 2100) ^ 700)) :=
        mul_le_mul e1 e2 (by positivity) (mul_nonneg (by positivity) (mul_nonneg zero_le_two (hxr _)))
    _ = x ^ |a| * (2 * x ^ 2 * (2 * x ^ (2 * A + 2))) * (4 * Θ ^ 2100450) := by ring
    _ ≤ x ^ |a| * (Θ * Θ) * (Θ * Θ ^ 2100450) :=
        mul_le_mul (mul_le_mul_of_nonneg_left w716148 (hxr _))
          (mul_le_mul_of_nonneg_right (by linarith only [w472762]) (by positivity)) (by positivity)
          (mul_nonneg (hxr _) (by positivity))
    _ = x ^ |a| * Θ ^ 2100453 := by ring
    _ ≤ x ^ (|a| + 10) * Θ ^ (10 ^ 7) :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only))
          (pow_le_pow_right₀ w650868 (by norm_num)) (by positivity) (hxr _)

theorem w011560 {ι : Type} [Fintype ι] (P : ι → w920300.w189047) (hP : ∀ i j k, P i j k ≤ 1) {η c x : ℝ} {r : ℕ}
    (w458178 : 0 < η) (w387727 : η ≤ 1) (hc1 : 1 ≤ c) (hc : c ≤ 2) (hrx : (r : ℝ) ≤ x) :
    ∑ i, w920300.w189047.wt (P i) η r 0 ⌈Real.log c / η⌉ ≤ Fintype.card ι * (5 * x) := by
  have w532320 : 0 ≤ ⌈Real.log c / η⌉ := Int.ceil_nonneg (div_nonneg (Real.log_nonneg hc1) w458178.le)
  have w354342 : Real.exp (⌈Real.log c / η⌉ * η) ≤ 6 := by
    have h1 : (⌈Real.log c / η⌉ : ℝ) < Real.log c / η + 1 := Int.ceil_lt_add_one _
    have h2 := mul_lt_mul_of_pos_right h1 w458178
    rw [add_mul, div_mul_cancel₀ _ w458178.ne', one_mul] at h2
    have h3 := mul_le_mul_of_nonneg_right hc (Real.exp_pos 1).le
    calc Real.exp (⌈Real.log c / η⌉ * η) ≤ Real.exp (Real.log c + 1) :=
          Real.exp_le_exp.mpr (by linarith only [h2, w387727])
      _ = c * Real.exp 1 := by rw [Real.exp_add, Real.exp_log (by linarith only [hc1])]
      _ ≤ 6 := by linarith only [h3, Real.exp_one_lt_d9]
  have hw : ∀ i, w920300.w189047.wt (P i) η r 0 ⌈Real.log c / η⌉ ≤ 5 * x := by
    intro i
    have h1 := w920300.v599355.w148757.w765526 (P i) (hP i) w458178.le r w532320
    have h2 : (r : ℝ) * (Real.exp (⌈Real.log c / η⌉ * η) - 1) ≤ r * 5 :=
      mul_le_mul_of_nonneg_left (by linarith only [w354342]) (Nat.cast_nonneg _)
    linarith only [h1, h2, hrx]
  calc ∑ i, w920300.w189047.wt (P i) η r 0 ⌈Real.log c / η⌉ ≤ ∑ _i : ι, 5 * x := Finset.sum_le_sum fun i _ => hw i
    _ = Fintype.card ι * (5 * x) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem w099896 {w473844 CP E n : ℝ} (w686387 : 0 ≤ w473844) (w095606 : 0 ≤ CP) (hE : 0 ≤ E) (hn : 3 ≤ n) :
    w473844 * (CP * (E + n ^ 2) + n ^ 2) ≤ w473844 * (CP + 1) * (E + n ^ 2 * Real.log n) := by
  have hln : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith only [hn])]; linarith only [Real.exp_one_lt_d9, hn]
  have e1 : n ^ 2 ≤ n ^ 2 * Real.log n := le_mul_of_one_le_right (sq_nonneg _) hln
  have e2 := mul_le_mul_of_nonneg_left e1 (by linarith only [w095606] : (0 : ℝ) ≤ CP + 1)
  have h1 : CP * (E + n ^ 2) + n ^ 2 ≤ (CP + 1) * (E + n ^ 2 * Real.log n) := by nlinarith only [e2, hE]
  have := mul_le_mul_of_nonneg_left h1 w686387
  linarith only [this]

theorem w530586 {x n q : ℝ} (hL : 2 ≤ Real.log x) (w362824 : Real.log x ^ 6 ≤ x) (w143865 : 0 ≤ n) (hnx : n ≤ x)
    (hq : q ≤ 2 * n * Real.log x ^ 3) : q ≤ x ^ 2 := by
  have w262360 : 0 ≤ Real.log x := by linarith only [hL]
  have h2 : (2 : ℝ) ≤ Real.log x ^ 3 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL 3)
  have h3 : 2 * Real.log x ^ 3 ≤ Real.log x ^ 3 * Real.log x ^ 3 :=
    mul_le_mul_of_nonneg_right h2 (pow_nonneg w262360 3)
  have h4 : Real.log x ^ 3 * Real.log x ^ 3 = Real.log x ^ 6 := by ring
  have w614502 : 2 * Real.log x ^ 3 ≤ x := by linarith only [h3, h4, w362824]
  have h5 : n * (2 * Real.log x ^ 3) ≤ x * x := mul_le_mul hnx w614502 (by positivity) (by linarith only [w143865, hnx])
  nlinarith only [hq, h5]

theorem w185282 {x p : ℝ} (hx : 100 ≤ x) (hp : 1 ≤ p) : x ^ (-p) ≤ 1 / 100 := by
  have h1 := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx] : (1 : ℝ) ≤ x) (by linarith only [hp] :
    -p ≤ -1)
  rw [Real.rpow_neg_one] at h1
  exact h1.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) hx)

theorem w239069 {x β n : ℝ} {r : ℕ} (hβ : 0 < β) (w631328 : β ≤ 1 / 500) (hx : 10 ^ 4 ≤ x) (w332909 : 62 / β ≤ x)
    (hnx : n ≤ x) (hrn : (r : ℝ) ≤ n) :
    (⌈60 * (r : ℝ) / β⌉₊ : ℝ) ≤ 60 * n / β + 1 ∧ (⌈60 * (r : ℝ) / β⌉₊ : ℝ) + 1 ≤ x ^ 2 := by
  have hx0 : 0 < x := by linarith only [hx]
  have w076686 : (⌈60 * (r : ℝ) / β⌉₊ : ℝ) ≤ 60 * n / β + 1 := by
    have h1 := Nat.ceil_lt_add_one (div_nonneg (by positivity : (0 : ℝ) ≤ 60 * r) hβ.le)
    have h2 : 60 * (r : ℝ) / β ≤ 60 * n / β := div_le_div_of_nonneg_right (by linarith only [hrn]) hβ.le
    linarith only [h1, h2]
  refine ⟨w076686, ?_⟩
  have e1 : x * (62 / β) ≤ x * x := mul_le_mul_of_nonneg_left w332909 hx0.le
  have e2 : 60 * n / β ≤ 60 * x / β := div_le_div_of_nonneg_right (by linarith only [hnx]) hβ.le
  have w694113 : 2 ≤ 2 * x / β := by
    rw [le_div_iff₀ hβ]; nlinarith only [hx, w631328, hβ]
  have w033666 : x * (62 / β) = 60 * x / β + 2 * x / β := by ring
  have w574061 : x ^ 2 = x * x := sq x
  linarith only [w076686, e1, e2, w694113, w033666, w574061]

theorem w174030 {x C' : ℝ} {n r G' : ℕ} (hC : |C'| + 7 ≤ Real.log x) (hL : 2 ≤ Real.log x) (hrn : r ≤ n)
    (hG : (G' : ℝ) ≤ |C'| * Real.log x) : ((6 * n + (G' + 1) * r : ℕ) : ℝ) ≤ 2 * n * Real.log x ^ 3 := by
  have w262360 : 0 ≤ Real.log x := by linarith only [hL]
  have w819175 := abs_nonneg C'
  have w753805 : (r : ℝ) ≤ n := by exact_mod_cast hrn
  push_cast
  have h2 : 7 + |C'| * Real.log x ≤ 2 * Real.log x ^ 3 := by
    have h3 : (7 + |C'|) * Real.log x ≤ Real.log x * Real.log x :=
      mul_le_mul_of_nonneg_right (by linarith only [hC]) w262360
    have h4 : Real.log x * Real.log x ≤ Real.log x ^ 3 := by nlinarith only [hL]
    linarith only [h3, h4, hL, w819175, pow_nonneg w262360 3]
  have h3 : ((G' : ℝ) + 1) * r ≤ (|C'| * Real.log x + 1) * n :=
    mul_le_mul (by linarith only [hG]) w753805 (Nat.cast_nonneg _)
      (by have := mul_nonneg w819175 w262360; linarith only [this])
  have h4 : (n : ℝ) * (7 + |C'| * Real.log x) ≤ n * (2 * Real.log x ^ 3) :=
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  linarith only [h3, h4]

theorem w801928 {Y : ℝ} (hY : 1 ≤ Y) : (⌈Y⌉₊ : ℝ) ≤ 2 * Y := by
  have := Nat.ceil_lt_add_one (by linarith only [hY] : (0 : ℝ) ≤ Y); linarith only [this, hY]

theorem v728609 {x a b : ℝ} {c r w : ℕ} (hx : 10 ^ 4 ≤ x) (hc : (c : ℝ) ≤ x ^ |a|) (hr : (r : ℝ) + 1 ≤ 2 * x)
    (hw : (w : ℝ) + 1 ≤ x ^ 2) (hb : |a| + 4 ≤ b) : (c : ℝ) * ((r : ℝ) + 1) * ((w : ℝ) + 1) ≤ x ^ b := by
  have hx0 : 0 < x := by linarith only [hx]
  have hxr : ∀ p : ℝ, 0 ≤ x ^ p := fun p => Real.rpow_nonneg hx0.le p
  have e1 : (c : ℝ) * ((r : ℝ) + 1) * ((w : ℝ) + 1) ≤ x ^ |a| * (2 * x) * x ^ 2 :=
    mul_le_mul (mul_le_mul hc hr (by positivity) (hxr _)) hw (by positivity)
      (mul_nonneg (hxr _) (by linarith only [hx]))
  have e2 : x ^ |a| * (2 * x) * x ^ 2 ≤ x ^ |a| * x ^ 4 := by
    have h4 : 0 ≤ x ^ |a| * (x ^ 4 - 2 * x * x ^ 2) :=
      mul_nonneg (hxr _) (by nlinarith only [hx, mul_nonneg hx0.le (sq_nonneg x)])
    nlinarith only [h4]
  rw [← Real.rpow_natCast x 4, ← Real.rpow_add hx0] at e2
  exact e1.trans (e2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx]) (by push_cast; linarith only [hb])))

theorem v351515 {x a b M : ℝ} (hx : 10 ^ 4 ≤ x) (hM1 : 1 ≤ M) (hM : M ≤ x ^ |a| * (2 * x))
    (hb : |a| + 3 ≤ b) : x * Real.sqrt M ≤ x ^ b := by
  have hx0 : 0 < x := by linarith only [hx]
  have hxr : ∀ p : ℝ, 0 ≤ x ^ p := fun p => Real.rpow_nonneg hx0.le p
  have h1 : Real.sqrt M ≤ M := Real.sqrt_le_iff.mpr ⟨by linarith only [hM1], by nlinarith only [hM1]⟩
  have h2 : x * (x ^ |a| * (2 * x)) ≤ x ^ |a| * x ^ 3 := by
    have h4 : 0 ≤ x ^ |a| * (x ^ 3 - 2 * x * x) :=
      mul_nonneg (hxr _) (by nlinarith only [hx, mul_nonneg hx0.le hx0.le])
    nlinarith only [h4]
  rw [← Real.rpow_natCast x 3, ← Real.rpow_add hx0] at h2
  calc x * Real.sqrt M ≤ x * (x ^ |a| * (2 * x)) := mul_le_mul_of_nonneg_left (h1.trans hM) hx0.le
    _ ≤ x ^ (|a| + ((3 : ℕ) : ℝ)) := h2
    _ ≤ x ^ b := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx]) (by push_cast; linarith only [hb])

theorem w500968 {x a b : ℝ} (hx : 10 ^ 4 ≤ x) (hb : |a| + 6 ≤ b) : x ^ |a| * (2 * x) * x ^ 4 ≤ x ^ b := by
  have hx0 : 0 < x := by linarith only [hx]
  have h4 : x ^ |a| * (2 * x) * x ^ 4 ≤ x ^ |a| * x ^ 6 := by
    have h5 : 0 ≤ x ^ |a| * (x ^ 6 - 2 * x * x ^ 4) :=
      mul_nonneg (Real.rpow_nonneg hx0.le _) (by nlinarith only [hx, pow_nonneg hx0.le 5])
    nlinarith only [h5]
  rw [← Real.rpow_natCast x 6, ← Real.rpow_add hx0] at h4
  exact h4.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx]) (by push_cast; linarith only [hb]))

theorem w407266 {x A b : ℝ} {h₀ r e : ℕ} (hx : 10 ^ 4 ≤ x) (hA : 1 / 2 ≤ A) (hb : 2 * A + 3 ≤ b)
    (h2 : (2 : ℝ) ^ h₀ ≤ 2 * x ^ (2 * A + 2)) (hlo : x ^ (2 * A + 2) < 2 ^ h₀) (hr : (r : ℝ) ≤ x)
    (he : (e : ℝ) ≤ x ^ 2) : (2 : ℝ) ^ h₀ ≤ (x ^ b) ^ 2100 ∧ (r : ℝ) * e ≤ 2 ^ h₀ := by
  have hx0 : 0 < x := by linarith only [hx]
  have hx1 : 1 ≤ x := by linarith only [hx]
  have w650868 : 1 ≤ x ^ b := Real.one_le_rpow hx1 (by linarith only [hA, hb])
  refine ⟨?_, ?_⟩
  · have h1 : x * x ^ (2 * A + 2) ≤ x ^ b := by
      rw [mul_comm, ← Real.rpow_add_one hx0.ne']
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hb])
    have h3 : 2 * x ^ (2 * A + 2) ≤ x * x ^ (2 * A + 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [hx]) (Real.rpow_nonneg hx0.le _)
    exact (h2.trans (h3.trans h1)).trans (le_self_pow₀ w650868 (by norm_num))
  · have h3 : (r : ℝ) * e ≤ x * x ^ 2 := mul_le_mul hr he (Nat.cast_nonneg _) hx0.le
    have h4 : x * x ^ 2 ≤ x ^ (2 * A + 2) := by
      rw [show x * x ^ 2 = x ^ ((3 : ℕ) : ℝ) by rw [Real.rpow_natCast]; ring]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith only [hA])
    linarith only [h3, h4, hlo]

end w920300.v468098.v426013.w880347
