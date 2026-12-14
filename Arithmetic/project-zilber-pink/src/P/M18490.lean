module
public import P.M91243
public import P.M98476
public import P.M59638
public import P.M14136
public import P.M44019
public import P.M65960
public import P.M38995
public import P.M88122

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w178387
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

theorem w593933 {x : ℝ} (hx : 1 ≤ x) :
    ∃ K : ℕ, 1 ≤ K ∧ 4 * x < 2 ^ (K + 1) ∧ (2 : ℝ) ^ (K + 1) ≤ 8 * x := by
  obtain ⟨m, hm1, w304552⟩ := exists_nat_pow_near (show 1 ≤ 4 * x by linarith) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨m, ?_, w304552, ?_⟩
  · by_contra h
    push_neg at h
    rcases Nat.lt_one_iff.mp h with rfl
    norm_num at w304552
    linarith
  · rw [pow_succ]
    linarith

theorem w809469 {x : ℝ} {K : ℕ} (h : (2 : ℝ) ^ (K + 1) ≤ 8 * x) :
    4 * ((K : ℝ) + 1) ≤ 6 * Real.log (8 * x) := by
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at h2
  push_cast at h2
  have hl := Real.log_two_gt_d9
  have w532320 : (0 : ℝ) ≤ (K : ℝ) + 1 := by positivity
  nlinarith

theorem w969644 {x β C : ℝ} {s r t : ℕ} (hx : 0 < x) (hβ : 0 ≤ β) (hC : 6 * C ≤ x ^ r)
    (ht : t = s + 50 + r) : C * β * x ^ s / x ^ t ≤ β * (x ^ 50)⁻¹ / 6 := by
  subst ht
  rw [div_le_div_iff₀ (by positivity) (by norm_num), pow_add, pow_add]
  have w502008 : (x ^ 50)⁻¹ * x ^ 50 = 1 := inv_mul_cancel₀ (by positivity)
  have hbs : 0 ≤ β * x ^ s := by positivity
  calc C * β * x ^ s * 6 = β * x ^ s * (6 * C) := by ring
    _ ≤ β * x ^ s * x ^ r := mul_le_mul_of_nonneg_left hC hbs
    _ = β * (x ^ 50)⁻¹ * (x ^ s * x ^ 50 * x ^ r) := by
        rw [show β * (x ^ 50)⁻¹ * (x ^ s * x ^ 50 * x ^ r) = β * x ^ s * x ^ r * ((x ^ 50)⁻¹ * x ^ 50) by ring,
          w502008, mul_one]

theorem w319290 {x β : ℝ} (hx : 100 ≤ x) (hβ : 0 ≤ β) :
    16 * β * x ^ 9 / x ^ 60 + 8 * β * x ^ 6 / x ^ 270 + 24 * β * x ^ 0 / x ^ 870 ≤ β * x ^ (-50 : ℤ) / 2 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have e1 := w969644 (C := 16) (s := 9) (r := 1) (t := 60) hx0 hβ (by rw [pow_one]; linarith) rfl
  have e2 := w969644 (C := 8) (s := 6) (r := 214) (t := 270) hx0 hβ
    (by have := le_self_pow₀ hx1 (show (214 : ℕ) ≠ 0 by norm_num); linarith) rfl
  have w694113 := w969644 (C := 24) (s := 0) (r := 820) (t := 870) hx0 hβ
    (by
      have h2 := pow_le_pow_right₀ hx1 (show 2 ≤ 820 by norm_num)
      nlinarith) rfl
  have hz : x ^ (-50 : ℤ) = (x ^ 50)⁻¹ := by rw [zpow_neg, zpow_ofNat]
  rw [hz]
  linarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem w677738 {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772]
    {N : ℕ} [NeZero N] {w340002 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (w340002 γ)] (w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002)
    (w250134 : w124944 w696289 ∅) (w080981 : w.w451918 c sc g) (hc : 1000 ≤ c) (w465045 : ℝ) (hT : sc.T = w465045 ^ 30)
    (w533739 : 100 ≤ w465045) (hβ : w465045 ^ 39 ≤ g.β) (w331395 : Real.log g.β ≤ sc.T) (p : v921748 L) (hP : (w147085 p : ℝ) ≤ w465045) (w106705 : w696289.w056814 = g.β)
    (z : w.W.M.F) (hz : w950391 w.tov166225 z) (w815141 : w225675 z ≤ g.β * w465045 ^ 3) (xs : ℕ → w.W.M.F)
    (hxs : ∀ u : ℕ, (u : ℝ) ≤ 8 * w147085 p * g.β * sc.T ^ 2 →
      dist (((w250134.k : ℝ≥0))⁻¹ • (w250134.D.v565840.v892529 (((u : 𝓞 L) : L), 1)).w219048) (w696289.w056814.toNNReal • xs u) ≤ g.β / sc.T ^ 9)
    (hxn : ∀ u, w225675 (xs u) ≤ w465045 ^ 3) :
    ∃ u₀ u₁ : ℕ, u₀ % w147085 p = 0 ∧ u₁ % w147085 p = 1 ∧ (u₀ : ℝ) ≤ 8 * w147085 p * g.β * sc.T ^ 2 ∧
      (u₁ : ℝ) ≤ 8 * w147085 p * g.β * sc.T ^ 2 ∧
      (w.v485645 p).b (xs u₀) ((w.v485645 p).v885041 z) ≤ (w.v485645 p).b (xs u₁) ((w.v485645 p).v885041 z) +
        6 * Real.log (8 * g.β * sc.T ^ 2) * max w696289.D₁ 0 / g.β + g.β * w465045 ^ (-50 : ℤ) / 2 := by
  classical
  have hm : v296260 (w.W.M.Sub Unit) = 1 := (w.v485645 p).w136977
  have w404670 : 0 < w465045 := by linarith
  have w857782 : (1 : ℝ) ≤ w465045 := by linarith
  have w318966 : w465045 ≤ sc.T := by rw [hT]; exact le_self_pow₀ w857782 (by norm_num)
  have w414016 : (1 : ℝ) ≤ sc.T := w857782.trans w318966
  have w814361 : 0 < g.β := g.w751549
  have w195375 : 1 ≤ g.β := (one_le_pow₀ w857782).trans hβ
  have w350689 : 1 ≤ g.β * sc.T ^ 2 := one_le_mul_of_one_le_of_one_le w195375 (one_le_pow₀ w414016)
  have ha0 : 0 < g.β * sc.T ^ 2 := by linarith
  obtain ⟨n, w143865, hnb, hnd⟩ := w528661.w666593 w.tov166225 p hz
    (a := (g.β * sc.T ^ 2).toNNReal) (by simpa using ha0)
  rw [Real.coe_toNNReal _ ha0.le] at hnb hnd
  set D := 4 * w225675 z ^ 2 / (g.β * sc.T ^ 2) with w134855
  have w679477 : 0 ≤ w225675 z := dist_nonneg
  have hD0 : 0 ≤ D := by positivity
  have w973029 : sc.T ^ 2 = w465045 ^ 60 := by rw [hT]; ring
  have hD : D ≤ 4 * g.β * w465045 ^ 6 / w465045 ^ 60 := by
    have hz2 : w225675 z ^ 2 ≤ (g.β * w465045 ^ 3) ^ 2 := pow_le_pow_left₀ w679477 w815141 2
    rw [w134855, ← w973029, div_le_div_iff₀ ha0 (by positivity)]
    have h4 : 4 * w225675 z ^ 2 * sc.T ^ 2 ≤ 4 * (g.β * w465045 ^ 3) ^ 2 * sc.T ^ 2 := by gcongr
    linarith [h4, show 4 * (g.β * w465045 ^ 3) ^ 2 * sc.T ^ 2 = 4 * g.β * w465045 ^ 6 * (g.β * sc.T ^ 2) by ring]
  have w252782 : D ≤ g.β * w465045 ^ 6 := by
    have w264636 : (4 : ℝ) ≤ w465045 ^ 60 := by
      have := le_self_pow₀ w857782 (show (60 : ℕ) ≠ 0 by norm_num); linarith
    have : 4 * g.β * w465045 ^ 6 / w465045 ^ 60 ≤ g.β * w465045 ^ 6 := by
      rw [div_le_iff₀ (by positivity)]
      have : 0 ≤ g.β * w465045 ^ 6 := by positivity
      nlinarith
    linarith
  have hno : dist n v887503.o ≤ D + g.β * w465045 ^ 3 := by
    have h1 := dist_triangle n ((w.v485645 p).v885041 z) v887503.o
    rw [(w.v485645 p).w128974 z] at h1
    have h2 := w560912.w257955 hm z
    linarith
  obtain ⟨K, hK1, hK2, w053404⟩ := w593933 w350689
  obtain ⟨ib, hib⟩ := w883580.Field.w682013.w974372 (w.w683382 p)
  have hPp : (w147085 p).Prime := p.1.P.2
  have w552858 : (w.v485645 p).T.v001542 (w147085 p) := (w.w683382 p).w391798
  obtain ⟨j₀, w095346, j₁, hj₁, w633877⟩ := w883580.Field.w682013.w974496 (w.v485645 p) ib (fun S => hib Unit S) hPp w552858
    hK1 n w143865 hnb (by linarith) w250134.D.v565840 0 1
  have w423081 : ∀ u : ℕ, w250134.D.v565840.v892529 ((((u : ℤ)) : L), 1) = w250134.D.v565840.v892529 ((((u : 𝓞 L)) : L), 1) := by
    intro u
    rw [show (((u : ℤ)) : L) = (((u : 𝓞 L)) : L) by simp]
  have c0 : ((0 : ℤ) + (w147085 p : ℤ) * (j₀ : ℤ)) = ((w147085 p * j₀ : ℕ) : ℤ) := by push_cast; ring
  have c1 : ((1 : ℤ) + (w147085 p : ℤ) * (j₁ : ℤ)) = ((1 + w147085 p * j₁ : ℕ) : ℤ) := by push_cast; ring
  rw [c0, c1, w423081, w423081] at w633877
  have w895930 : (2 : ℝ) ≤ w147085 p := by exact_mod_cast hPp.two_le
  have w462571 : (2 : ℝ) ^ (K + 1) = 4 * 2 ^ (K - 1) := by
    rw [show K + 1 = (K - 1) + 2 by omega, pow_add]; ring
  have h2K : (2 : ℝ) ^ (K - 1) ≤ 2 * (g.β * sc.T ^ 2) := by linarith
  have hPa : 0 ≤ (w147085 p : ℝ) * (g.β * sc.T ^ 2) := by positivity
  have w378175 : 2 ≤ (w147085 p : ℝ) * (g.β * sc.T ^ 2) := by nlinarith
  have hu0 : ((w147085 p * j₀ : ℕ) : ℝ) ≤ 8 * w147085 p * g.β * sc.T ^ 2 := by
    have hj : (j₀ : ℝ) + 1 ≤ 2 ^ (K - 1) := by exact_mod_cast Nat.lt_iff_add_one_le.mp w095346
    have := mul_le_mul_of_nonneg_left (show (j₀ : ℝ) ≤ 2 * (g.β * sc.T ^ 2) by linarith)
      (show (0 : ℝ) ≤ w147085 p by linarith)
    push_cast
    nlinarith
  have hu1 : ((1 + w147085 p * j₁ : ℕ) : ℝ) ≤ 8 * w147085 p * g.β * sc.T ^ 2 := by
    have hj : (j₁ : ℝ) + 1 ≤ 2 ^ (K - 1) := by exact_mod_cast Nat.lt_iff_add_one_le.mp hj₁
    have := mul_le_mul_of_nonneg_left (show (j₁ : ℝ) ≤ 2 * (g.β * sc.T ^ 2) by linarith)
      (show (0 : ℝ) ≤ w147085 p by linarith)
    push_cast
    nlinarith
  have hk : (sc.T ^ 60 : ℝ) ≤ w250134.k := by rw [w250134.hk]; exact Nat.le_ceil _
  have w532320 : (0 : ℝ) < w250134.k := lt_of_lt_of_le (by positivity) hk
  have hbs : ∀ (ξ : ℝ≥0) (y : w.W.M.F) (m : (w.v485645 p).T.tow738040.X),
      (w.v485645 p).b (ξ • y) m = ξ * (w.v485645 p).b y m := by
    intro ξ y m
    simpa using (w.v485645 p).w110835 ξ 0 y m
  have w829029 : ∀ (y : w.W.M.F) (m : (w.v485645 p).T.tow738040.X), (w.v485645 p).b y.w219048 m = (w.v485645 p).b y m := by
    intro y m
    have h' := (w.v485645 p).w110835 1 (-y.v463997) y m
    rw [one_smul, NNReal.coe_one, one_mul] at h'
    exact h'
  have hY : ∀ u : ℕ, (u : ℝ) ≤ 8 * w147085 p * g.β * sc.T ^ 2 →
      dist (xs u) ((g.β.toNNReal)⁻¹ • (((w250134.k : ℝ≥0))⁻¹ • (w250134.D.v565840.v892529 (((u : 𝓞 L) : L), 1)).w219048)) ≤
        (sc.T ^ 9)⁻¹ := by
    intro u hu
    have h1 := hxs u hu
    rw [w106705] at h1
    have hb' : g.β.toNNReal ≠ 0 := by simpa using w814361
    have w713276 := w814361.ne'
    rw [← inv_smul_smul₀ hb' (xs u), w357961.w903466.w889043, dist_comm, NNReal.coe_inv,
      Real.coe_toNNReal _ w814361.le]
    calc g.β⁻¹ * dist _ _ ≤ g.β⁻¹ * (g.β / sc.T ^ 9) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (sc.T ^ 9)⁻¹ := by field_simp
  have w098717 : ∀ u : ℕ,
      (w.v485645 p).b ((g.β.toNNReal)⁻¹ • (((w250134.k : ℝ≥0))⁻¹ • (w250134.D.v565840.v892529 (((u : 𝓞 L) : L), 1)).w219048)) n =
        g.β⁻¹ * ((w250134.k : ℝ)⁻¹ * (w.v485645 p).b (w250134.D.v565840.v892529 (((u : 𝓞 L) : L), 1)) n) := by
    intro u
    rw [hbs, hbs, w829029, NNReal.coe_inv, Real.coe_toNNReal _ w814361.le, NNReal.coe_inv, NNReal.coe_natCast]
  have hR : ∀ u : ℕ, |(w.v485645 p).b (xs u) n - (w.v485645 p).b (xs u) ((w.v485645 p).v885041 z)| ≤
      2 * w465045 ^ 3 * D := by
    intro u
    refine ((w.v485645 p).w388680 (xs u) w143865 (w528661.w247495 _ z)).trans ?_
    have h3 := hxn u
    have hd := hnd
    gcongr
  have hL : ∀ u : ℕ, (u : ℝ) ≤ 8 * w147085 p * g.β * sc.T ^ 2 →
      |(w.v485645 p).b (xs u) n -
        (w.v485645 p).b ((g.β.toNNReal)⁻¹ • (((w250134.k : ℝ≥0))⁻¹ • (w250134.D.v565840.v892529 (((u : 𝓞 L) : L), 1)).w219048)) n| ≤
        2 * (sc.T ^ 9)⁻¹ * (D + g.β * w465045 ^ 3) := by
    intro u hu
    refine ((w.v485645 p).w917559 _ _ w143865).trans ?_
    have h3 := hY u hu
    gcongr
  have w245804 : w250134.D.v565840.v201174 ≤ (w250134.k : ℝ) * max w696289.D₁ 0 + w250134.err := by
    have := mul_le_mul_of_nonneg_left (le_max_left w696289.D₁ 0) w532320.le
    linarith [w250134.w350803]
  have w179243 : 4 * ((K : ℝ) + 1) ≤ 6 * Real.log (8 * g.β * sc.T ^ 2) := by
    have := w809469 w053404
    rwa [← mul_assoc] at this
  have w154330 : Real.log (8 * g.β * sc.T ^ 2) ≤ 4 * sc.T := by
    have w376869 : (0 : ℝ) < 8 * g.β := by positivity
    rw [Real.log_mul w376869.ne' (by positivity), Real.log_mul (by norm_num) w814361.ne', Real.log_pow]
    have w412565 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)
    have w864910 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < sc.T by linarith)
    push_cast
    linarith
  have w159830 : g.β⁻¹ * ((w250134.k : ℝ)⁻¹ * (4 * ((K : ℝ) + 1) * w250134.D.v565840.v201174)) ≤
      6 * Real.log (8 * g.β * sc.T ^ 2) * max w696289.D₁ 0 / g.β + 24 * g.β * w465045 ^ 0 / w465045 ^ 870 := by
    have w671926 : (0 : ℝ) ≤ 4 * ((K : ℝ) + 1) := by positivity
    have w713276 := w814361.ne'
    have w895601 := w532320.ne'
    have w586911 : g.β⁻¹ * ((w250134.k : ℝ)⁻¹ * (4 * ((K : ℝ) + 1) * w250134.D.v565840.v201174)) ≤
        g.β⁻¹ * ((w250134.k : ℝ)⁻¹ * (4 * ((K : ℝ) + 1) * ((w250134.k : ℝ) * max w696289.D₁ 0 + w250134.err))) := by
      gcongr
    have w651658 : g.β⁻¹ * ((w250134.k : ℝ)⁻¹ * (4 * ((K : ℝ) + 1) * ((w250134.k : ℝ) * max w696289.D₁ 0 + w250134.err))) =
        4 * ((K : ℝ) + 1) * max w696289.D₁ 0 / g.β + 4 * ((K : ℝ) + 1) * w250134.err / (g.β * w250134.k) := by
      field_simp
    have step3 : 4 * ((K : ℝ) + 1) * max w696289.D₁ 0 / g.β ≤ 6 * Real.log (8 * g.β * sc.T ^ 2) * max w696289.D₁ 0 / g.β := by
      have := le_max_right w696289.D₁ 0
      gcongr
    have step4 : 4 * ((K : ℝ) + 1) * w250134.err / (g.β * w250134.k) ≤ 24 * g.β * w465045 ^ 0 / w465045 ^ 870 := by
      have w199158 : 4 * ((K : ℝ) + 1) ≤ 24 * sc.T := by linarith
      have hnum : 4 * ((K : ℝ) + 1) * w250134.err ≤ (24 * sc.T) * (g.β ^ 2 * sc.T ^ 30) :=
        mul_le_mul w199158 w250134.w595755 w250134.w354834 (by positivity)
      have hden : g.β * sc.T ^ 60 ≤ g.β * w250134.k := mul_le_mul_of_nonneg_left hk w814361.le
      calc 4 * ((K : ℝ) + 1) * w250134.err / (g.β * w250134.k) ≤ (24 * sc.T) * (g.β ^ 2 * sc.T ^ 30) / (g.β * sc.T ^ 60) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 24 * g.β * w465045 ^ 0 / w465045 ^ 870 := by
            have w348468 := w404670.ne'
            have w248974 : sc.T ^ 30 = w465045 ^ 900 := by rw [hT]; ring
            have w474264 : sc.T ^ 60 = w465045 ^ 1800 := by rw [hT]; ring
            rw [w248974, w474264, hT]
            field_simp
    linarith
  have w400209 : 4 * w465045 ^ 3 * D ≤ 16 * g.β * w465045 ^ 9 / w465045 ^ 60 := by
    calc 4 * w465045 ^ 3 * D ≤ 4 * w465045 ^ 3 * (4 * g.β * w465045 ^ 6 / w465045 ^ 60) := by gcongr
      _ = 16 * g.β * w465045 ^ 9 / w465045 ^ 60 := by ring
  have w238992 : 4 * (sc.T ^ 9)⁻¹ * (D + g.β * w465045 ^ 3) ≤ 8 * g.β * w465045 ^ 6 / w465045 ^ 270 := by
    have w859713 : g.β * w465045 ^ 3 ≤ g.β * w465045 ^ 6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by norm_num)) w814361.le
    calc 4 * (sc.T ^ 9)⁻¹ * (D + g.β * w465045 ^ 3) ≤ 4 * (sc.T ^ 9)⁻¹ * (2 * (g.β * w465045 ^ 6)) := by
          gcongr
          linarith
      _ = 8 * g.β * w465045 ^ 6 / w465045 ^ 270 := by
          have w004267 : sc.T ^ 9 = w465045 ^ 270 := by rw [hT]; ring
          rw [w004267]; ring
  have w482615 := w319290 w533739 w814361.le
  refine ⟨w147085 p * j₀, 1 + w147085 p * j₁, Nat.mul_mod_right _ _, ?_, hu0, hu1, ?_⟩
  · rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hPp.one_lt
  · have w575353 := abs_le.mp (hR (w147085 p * j₀))
    have r1 := abs_le.mp (hR (1 + w147085 p * j₁))
    have w702372 := abs_le.mp (hL _ hu0)
    have l1 := abs_le.mp (hL _ hu1)
    have w253539 := w098717 (w147085 p * j₀)
    have w223984 := w098717 (1 + w147085 p * j₁)
    have w211779 : (0 : ℝ) ≤ g.β⁻¹ := by positivity
    have hki : (0 : ℝ) ≤ (w250134.k : ℝ)⁻¹ := by positivity
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w633877 hki) w211779
    linarith

end w883580.Field.v690086.w993584.w178387
