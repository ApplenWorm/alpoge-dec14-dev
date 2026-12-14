module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory Set
namespace w357961

theorem w936332 {g : ℝ → ℝ} {x z : ℝ} (hxz : x ≤ z) (cont : ContinuousOn g (Icc x z))
    (mid : ∀ c h, 0 ≤ h → x ≤ c - h → c + h ≤ z → 2 * g c ≤ g (c - h) + g (c + h))
    (hx : g x = 0) (hz : g z = 0) :
    ∀ y ∈ Icc x z, g y ≤ 0 := by
  intro y hy
  by_contra! hpos
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨y, hy⟩ cont
  have hle : ∀ u ∈ Icc x z, g u ≤ g m := hmax
  obtain ⟨w, ⟨hw, w777156 : g w = g m⟩, w464930⟩ := (isCompact_Icc.of_isClosed_subset
    (cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
    inter_subset_left).exists_isLeast ⟨m, hm, rfl⟩
  have := hle y hy
  have hxw : x < w := hw.1.lt_of_ne (by rintro rfl; linarith)
  have hwz : w < z := hw.2.lt_of_ne (by rintro rfl; linarith)
  set d := min (w - x) (z - w)
  have w110546 : d ≤ w - x := min_le_left _ _
  have w469865 : d ≤ z - w := min_le_right _ _
  have w579870 : 0 < d := lt_min (by linarith) (by linarith)
  have hlo : g (w - d) < g m := (hle _ ⟨by linarith, by linarith⟩).lt_of_ne fun he => by
    linarith [w464930 ⟨⟨by linarith, by linarith⟩, he⟩]
  linarith [mid w d w579870.le (by linarith) (by linarith), hle (w + d) ⟨by linarith, by linarith⟩]

theorem w658362 {f : ℝ → ℝ} (cont : ContinuousOn f (Ici 0))
    (mid : ∀ c h, 0 ≤ h → 0 ≤ c - h → 2 * f c ≤ f (c - h) + f (c + h)) :
    ConvexOn ℝ (Ici 0) f := by
  refine convexOn_of_slope_mono_adjacent (convex_Ici 0) fun {x y z} (hx : 0 ≤ x) _ hxy hyz => ?_
  have := w936332 (g := fun s => (z - x) * f s - ((z - s) * f x + (s - x) * f z))
    (hxy.trans hyz).le ?_ ?_ (by simp) (by simp) y ⟨hxy.le, hyz.le⟩
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  · exact (continuousOn_const.mul (cont.mono fun s hs => mem_Ici.2 (hx.trans hs.1))).sub
      (by fun_prop)
  · intro c h hh h1 _
    have := mul_le_mul_of_nonneg_left (mid c h hh (by linarith)) (by linarith : 0 ≤ z - x)
    linarith

theorem w172601 {l : ℝ → ℝ} (w081924 : ∀ a b, 0 ≤ a → 0 ≤ b → l (a + b) = l a + l b)
    (hpos : ∀ a, 0 ≤ a → 0 ≤ l a) {a : ℝ} (ha : 0 ≤ a) : l a = a * l 1 := by
  have hmul : ∀ n : ℕ, ∀ b, 0 ≤ b → l (n * b) = n * l b := by
    intro n b hb
    induction n with
    | zero => simpa using w081924 0 0 le_rfl le_rfl
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, w081924 _ _ (by positivity) hb, ih]
      ring
  have hmono : ∀ u v, 0 ≤ u → u ≤ v → l u ≤ l v := by
    intro u v hu huv
    have := w081924 u (v - u) hu (by linarith)
    rw [add_sub_cancel] at this
    linarith [hpos (v - u) (by linarith)]
  have w083233 : ∀ m : ℕ, l m = m * l 1 := fun m => by simpa using hmul m 1 zero_le_one
  have l1 := hpos 1 zero_le_one
  have key : ∀ n : ℕ, n * |l a - a * l 1| ≤ l 1 := by
    intro n
    have hna : 0 ≤ (n : ℝ) * a := by positivity
    have h1 := Nat.floor_le hna
    have h2 := Nat.lt_floor_add_one ((n : ℝ) * a)
    have lo := hmono _ _ (Nat.cast_nonneg _) h1
    have hi := hmono _ _ hna h2.le
    rw [w081924 _ _ (Nat.cast_nonneg _) zero_le_one] at hi
    rw [hmul n a ha, w083233] at lo hi
    rcases abs_cases (l a - a * l 1) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith
  by_contra w713276
  have hd : 0 < |l a - a * l 1| := abs_pos.2 (sub_ne_zero.2 w713276)
  obtain ⟨n, hn⟩ := exists_nat_gt (l 1 / |l a - a * l 1|)
  rw [div_lt_iff₀ hd] at hn
  linarith [key n]

theorem w690284 {r : ℝ → ℝ} (anti : Antitone r) {x y : ℝ} (h : x ≤ y) :
    (y - x) * r y ≤ ∫ b in x..y, r b ∧ ∫ b in x..y, r b ≤ (y - x) * r x := by
  have hi : IntervalIntegrable r volume x y := anti.intervalIntegrable
  constructor
  · simpa using intervalIntegral.integral_mono_on h intervalIntegrable_const hi
      fun t ht => anti ht.2
  · simpa using intervalIntegral.integral_mono_on h hi intervalIntegrable_const
      fun t ht => anti ht.1

theorem w658641 {V r : ℝ → ℝ} (anti : Antitone r) {a c : ℝ} (hac : a ≤ c)
    (h : ∀ x y, a ≤ x → x ≤ y → (y - x) * r y ≤ V y - V x ∧ V y - V x ≤ (y - x) * r x) :
    V c - V a = ∫ b in a..c, r b := by
  set W : ℝ → ℝ := fun t => V t - ∫ b in a..t, r b with hW
  have step : ∀ x y, a ≤ x → x ≤ y → |W y - W x| ≤ (y - x) * (r x - r y) := by
    intro x y hx hxy
    have e : W y - W x = (V y - V x) - ∫ b in x..y, r b := by
      rw [hW, ← intervalIntegral.integral_interval_sub_left anti.intervalIntegrable
        anti.intervalIntegrable]
      ring
    rw [e, abs_le]
    constructor <;> linarith [w690284 anti hxy, h x y hx hxy]
  suffices h0 : |W c - W a| ≤ 0 by
    simp only [hW, intervalIntegral.integral_same, sub_zero] at h0
    linarith [abs_nonpos_iff.1 h0]
  refine ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat ((c - a) * (r a - r c)))
    (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set d := (c - a) / n with hd
  have w579870 : 0 ≤ d := div_nonneg (by linarith) hn'.le
  have key : ∀ k : ℕ, |W (a + k * d) - W a| ≤ d * (r a - r (a + k * d)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : (0 : ℝ) ≤ k * d := mul_nonneg k.cast_nonneg w579870
      have := step (a + k * d) (a + (k + 1) * d) (by linarith) (by linarith)
      push_cast
      linarith [abs_sub_le (W (a + (k + 1) * d)) (W (a + k * d)) (W a)]
  have e : a + n * d = c := by
    rw [hd]
    field_simp
    ring
  have := key n
  rwa [e, hd, div_mul_eq_mul_div] at this

theorem w157471 {f : ℝ → ℝ} {r : ℝ} (conv : ConvexOn ℝ (Ici 0) f)
    (pos : ∀ x, 0 ≤ f x) (le : ∀ x, 0 ≤ x → f x ≤ x * r)
    (lim : Tendsto (fun x => f (x + 1) - f x) atTop (𝓝 r)) :
    Tendsto (fun x => f x / x) atTop (𝓝 r) := by
  rw [Metric.tendsto_atTop] at lim ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := lim (ε / 2) (by positivity)
  set x0 := max M 0
  have hx0 : 0 ≤ x0 := le_max_right _ _
  have w059894 := (abs_lt.1 (hM x0 (le_max_left _ _))).1
  refine ⟨max (x0 + 1) (2 * x0 * r / ε + 1), fun y hy => ?_⟩
  have hy1 : x0 + 1 ≤ y := (le_max_left _ _).trans hy
  have w619423 := (div_lt_iff₀ hε).1 (((lt_add_one _).trans_le (le_max_right _ _)).trans_le hy)
  have hypos : 0 < y := by linarith
  have sec := conv.secant_mono (a := x0) (x := x0 + 1) (y := y) hx0
    (mem_Ici.2 (by linarith)) (mem_Ici.2 hypos.le) (by linarith) (by linarith) hy1
  rw [add_sub_cancel_left, div_one, le_div_iff₀ (by linarith)] at sec
  rw [Real.dist_eq, abs_sub_lt_iff, sub_lt_iff_lt_add, sub_lt_comm, div_lt_iff₀ hypos,
    lt_div_iff₀ hypos]
  constructor <;> nlinarith [le y hypos.le, pos x0, mul_nonneg hx0 hε.le,
    mul_le_mul_of_nonneg_right w059894.le (by linarith : (0 : ℝ) ≤ y - x0)]

end w357961
