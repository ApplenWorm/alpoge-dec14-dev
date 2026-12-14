module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory Set
namespace w357961

theorem w936332 {g : ℝ → ℝ} {x z : ℝ} (hxz : x ≤ z) (cont : ContinuousOn g (Icc x z))
    (mid : ∀ c h, 0 ≤ h → x ≤ c - h → c + h ≤ z → 2 * g c ≤ g (c - h) + g (c + h)) (hx : g x = 0) (hz : g z = 0) :
    ∀ y ∈ Icc x z, g y ≤ 0 := by
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hxz) cont
  suffices g c ≤ 0 from fun y hy => (hmax hy).trans this
  rcases le_total (c - x) (z - c) with h | h
  · have h₁ := mid c (c - x) (sub_nonneg.2 hc.1) (by linarith) (by linarith)
    have h₂ : g (c + (c - x)) ≤ g c := hmax ⟨by linarith [hc.1], by linarith⟩
    rw [sub_sub_cancel, hx] at h₁
    linarith
  · have h₁ := mid c (z - c) (sub_nonneg.2 hc.2) (by linarith) (by linarith)
    have h₂ : g (c - (z - c)) ≤ g c := hmax ⟨by linarith, by linarith [hc.2]⟩
    rw [add_sub_cancel, hz] at h₁
    linarith

theorem w658362 {f : ℝ → ℝ} (cont : ContinuousOn f (Ici 0))
    (mid : ∀ c h, 0 ≤ h → 0 ≤ c - h → 2 * f c ≤ f (c - h) + f (c + h)) : ConvexOn ℝ (Ici 0) f := by
  refine LinearOrder.convexOn_of_lt (convex_Ici 0) fun x hx z _ hxz a b ha hb hab => ?_
  obtain rfl : a = 1 - b := by linarith
  obtain ⟨s, hs⟩ : ∃ s, f z - f x = s * (z - x) := ⟨_, (div_mul_cancel₀ _ (sub_pos.2 hxz).ne').symm⟩
  have key := w936332 (g := fun y => f y - f x - s * (y - x)) hxz.le
    (((cont.mono fun y hy => hx.trans hy.1).sub continuousOn_const).sub (by fun_prop))
    (fun c h h₀ h₁ _ => by linarith [mid c h h₀ (hx.trans h₁)]) (by simp) (by linarith)
    ((1 - b) * x + b * z) ⟨by nlinarith, by nlinarith⟩
  have e : s * ((1 - b) * x + b * z - x) = b * (f z - f x) := by rw [hs]; ring
  simp only [smul_eq_mul]
  linarith

theorem w172601 {l : ℝ → ℝ} (w081924 : ∀ a b, 0 ≤ a → 0 ≤ b → l (a + b) = l a + l b)
    (hpos : ∀ a, 0 ≤ a → 0 ≤ l a) {a : ℝ} (ha : 0 ≤ a) : l a = a * l 1 := by
  have h0 : l 0 = 0 := by simpa using w081924 0 0 le_rfl le_rfl
  have hn : ∀ (n : ℕ) b, 0 ≤ b → l (n * b) = n * l b := fun n b hb => by
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [Nat.cast_succ, add_one_mul, w081924 _ _ (by positivity) hb, ih, add_one_mul]
  have mono : ∀ b c, 0 ≤ b → b ≤ c → l b ≤ l c := fun b c hb hbc => by
    have := w081924 b (c - b) hb (sub_nonneg.2 hbc)
    rw [add_sub_cancel] at this
    linarith [hpos (c - b) (sub_nonneg.2 hbc)]
  have key : ∀ n : ℕ, n * |l a - a * l 1| ≤ l 1 := fun n => by
    have hna : 0 ≤ n * a := by positivity
    have h₁ := Nat.floor_le hna
    have h₂ := (Nat.lt_floor_add_one (n * a)).le
    have h₃ := mono _ _ (Nat.cast_nonneg _) h₁
    have h₄ := mono _ _ hna h₂
    have h₅ := hn ⌊n * a⌋₊ 1 zero_le_one
    have h₆ := w081924 (⌊n * a⌋₊ : ℝ) 1 (Nat.cast_nonneg _) zero_le_one
    have h₇ := hpos 1 zero_le_one
    rw [mul_one] at h₅
    rw [hn n a ha] at h₃ h₄
    rw [← abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), ← abs_mul, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right h₁ h₇, mul_le_mul_of_nonneg_right h₂ h₇]
  by_contra w713276
  obtain ⟨n, hlt⟩ := exists_nat_gt (l 1 / |l a - a * l 1|)
  exact (key n).not_gt ((div_lt_iff₀ (abs_pos.2 (sub_ne_zero.2 w713276))).1 hlt)

theorem w690284 {r : ℝ → ℝ} (anti : Antitone r) {x y : ℝ} (h : x ≤ y) :
    (y - x) * r y ≤ ∫ b in x..y, r b ∧ ∫ b in x..y, r b ≤ (y - x) * r x := by
  have h₁ := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => r y) h intervalIntegrable_const
    anti.intervalIntegrable fun b hb => anti hb.2
  have h₂ := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => r x) h anti.intervalIntegrable
    intervalIntegrable_const fun b hb => anti hb.1
  rw [intervalIntegral.integral_const, smul_eq_mul] at h₁ h₂
  exact ⟨h₁, h₂⟩

theorem w658641 {V r : ℝ → ℝ} (anti : Antitone r) {a c : ℝ} (hac : a ≤ c)
    (h : ∀ x y, a ≤ x → x ≤ y → (y - x) * r y ≤ V y - V x ∧ V y - V x ≤ (y - x) * r x) :
    V c - V a = ∫ b in a..c, r b := by
  have step : ∀ δ, 0 ≤ δ → ∀ n : ℕ,
      |V (a + n * δ) - V a - ∫ b in a..(a + n * δ), r b| ≤ δ * (r a - r (a + n * δ)) := fun δ hδ n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have hx : a ≤ a + n * δ := le_add_of_nonneg_right (by positivity)
      have hy : a + n * δ ≤ a + n * δ + δ := le_add_of_nonneg_right hδ
      have h₁ := h _ _ hx hy
      have h₂ := w690284 anti hy
      rw [Nat.cast_succ, add_one_mul, ← add_assoc, ← intervalIntegral.integral_add_adjacent_intervals
        (b := a + n * δ) anti.intervalIntegrable anti.intervalIntegrable]
      rw [add_sub_cancel_left] at h₁ h₂
      rw [abs_le] at ih ⊢
      constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, ih.1, ih.2]
  have lim : Tendsto (fun n : ℕ => (c - a) / n * (r a - r c)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (c - a)).mul_const (r a - r c)
  rw [← sub_eq_zero, ← abs_nonpos_iff]
  refine ge_of_tendsto lim ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have := step ((c - a) / n) (div_nonneg (sub_nonneg.2 hac) n.cast_nonneg) n
  rwa [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne'), add_sub_cancel] at this

theorem w157471 {f : ℝ → ℝ} {r : ℝ} (conv : ConvexOn ℝ (Ici 0) f) (pos : ∀ x, 0 ≤ f x)
    (le : ∀ x, 0 ≤ x → f x ≤ x * r) (lim : Tendsto (fun x => f (x + 1) - f x) atTop (𝓝 r)) :
    Tendsto (fun x => f x / x) atTop (𝓝 r) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨ψ, hψ, hd⟩ := ((eventually_ge_atTop 0).and (lim.eventually_const_lt ha)).exists
    have low : Tendsto (fun x : ℝ => (1 - ψ / x) * (f (ψ + 1) - f ψ)) atTop (𝓝 (f (ψ + 1) - f ψ)) := by
      simpa using ((tendsto_const_nhds (x := ψ)).div_atTop tendsto_id |>.const_sub 1).mul_const (f (ψ + 1) - f ψ)
    filter_upwards [low.eventually_const_lt hd, eventually_ge_atTop (ψ + 1)] with x hx w112245
    have hx₀ : 0 < x := by linarith
    have slope := conv.secant_mono (a := ψ) (x := ψ + 1) (y := x) hψ (mem_Ici.2 (by linarith)) hx₀.le
      (by linarith) (by linarith) w112245
    rw [add_sub_cancel_left, div_one, le_div_iff₀ (by linarith)] at slope
    refine hx.trans_le ?_
    rw [one_sub_div hx₀.ne', div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith [pos ψ]) hx₀.le
  · filter_upwards [eventually_gt_atTop 0] with x hx
    refine lt_of_le_of_lt ?_ ha
    rw [div_le_iff₀' hx]
    exact le x hx.le

end w357961
