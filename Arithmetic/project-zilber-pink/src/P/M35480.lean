module
public import P.M60849
public import P.M06867
public import P.M45609
public import P.M04793

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

namespace w883580
open w357961 MeasureTheory

private theorem w458670 {g : w566519} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.w158275 i) (hj : μ ∈ g.w158275 j) :
    i = j := by
  simp only [w566519.w158275, Set.mem_Ioc] at hi hj
  have key : ∀ a b : ℕ, g.β * Real.exp (a * g.η) < μ → μ ≤ g.β * Real.exp ((b + 1) * g.η) → a < b + 1 := by
    intro a b h1 h2
    have h3 : Real.exp (a * g.η) < Real.exp ((b + 1) * g.η) :=
      lt_of_mul_lt_mul_left (h1.trans_le h2) g.w751549.le
    rw [Real.exp_lt_exp] at h3
    have h4 : (a : ℝ) < b + 1 := lt_of_mul_lt_mul_right h3 g.w890138.le
    exact_mod_cast h4
  have := key i j hi.1 hj.2
  have := key j i hj.1 hi.2
  omega

private theorem w482344 {g : w566519} {i : ℕ} {μ : ℝ} (hμ : μ ∈ g.w158275 i) : g.β < μ := by
  simp only [w566519.w158275, Set.mem_Ioc] at hμ
  calc g.β ≤ g.β * Real.exp (i * g.η) :=
        le_mul_of_one_le_right g.w751549.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.w890138.le))
    _ < μ := hμ.1

private theorem w231807 {g : w566519} {i : ℕ} (hi : i < g.K) :
    g.w158275 i ⊆ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) := by
  intro μ hμ
  refine ⟨w482344 hμ, ?_⟩
  simp only [w566519.w158275, Set.mem_Ioc] at hμ
  have w838541 : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast hi
  exact hμ.2.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right w838541 g.w890138.le)) g.w751549.le)

private theorem w915471 (g : w566519) {a b : ℕ} {μ : ℝ} (h1 : g.β * Real.exp (a * g.η) < μ)
    (h2 : μ ≤ g.β * Real.exp (b * g.η)) : ∃ i, a ≤ i ∧ i < b ∧ μ ∈ g.w158275 i := by
  have hβ := g.w751549
  have hη := g.w890138
  have hμ : 0 < μ := lt_of_le_of_lt (by positivity) h1
  set x := Real.log (μ / g.β) / g.η with hx
  have w549592 : μ = g.β * Real.exp (x * g.η) := by
    rw [hx, div_mul_cancel₀ _ hη.ne', Real.exp_log (div_pos hμ hβ)]
    field_simp
  have hax : (a : ℝ) < x := by
    rw [w549592] at h1
    have := lt_of_mul_lt_mul_left h1 hβ.le
    rw [Real.exp_lt_exp] at this
    exact lt_of_mul_lt_mul_right this hη.le
  have hxb : x ≤ b := by
    rw [w549592] at h2
    have := le_of_mul_le_mul_left h2 hβ
    rw [Real.exp_le_exp] at this
    exact le_of_mul_le_mul_right this hη
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg _) hax.le
  have hc1 : a < ⌈x⌉₊ := Nat.lt_ceil.mpr hax
  have hcb : ⌈x⌉₊ ≤ b := Nat.ceil_le.mpr hxb
  have hcx : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
  have hxc : x ≤ ⌈x⌉₊ := Nat.le_ceil x
  refine ⟨⌈x⌉₊ - 1, by omega, by omega, ?_⟩
  have hcast : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = ⌈x⌉₊ - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  simp only [w566519.w158275, Set.mem_Ioc, hcast]
  rw [w549592]
  constructor
  · apply mul_lt_mul_of_pos_left _ hβ
    rw [Real.exp_lt_exp]
    exact mul_lt_mul_of_pos_right (by linarith) hη
  · apply mul_le_mul_of_nonneg_left _ hβ.le
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by linarith) hη.le

private theorem w637409 {g : w566519} {i : ℕ} (L : ℕ) {μ : ℝ} (hμ : μ ∈ g.w158275 i) :
    Real.exp (L * g.η) * μ ∈ g.w158275 (i + L) := by
  simp only [w566519.w158275, Set.mem_Ioc] at hμ ⊢
  have he : 0 < Real.exp (L * g.η) := Real.exp_pos _
  push_cast
  constructor
  · calc g.β * Real.exp ((i + L) * g.η) = Real.exp (L * g.η) * (g.β * Real.exp (i * g.η)) := by
          rw [add_mul, Real.exp_add]; ring
      _ < Real.exp (L * g.η) * μ := mul_lt_mul_of_pos_left hμ.1 he
  · calc Real.exp (L * g.η) * μ ≤ Real.exp (L * g.η) * (g.β * Real.exp ((i + 1) * g.η)) :=
          mul_le_mul_of_nonneg_left hμ.2 he.le
      _ = g.β * Real.exp ((i + L + 1) * g.η) := by
          rw [show ((i : ℝ) + L + 1) * g.η = L * g.η + (i + 1) * g.η by ring, Real.exp_add]; ring

private theorem w854255 (g : w566519) (c : ℕ → ℝ) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.w158275 i) :
    ∑ j ∈ Finset.range g.K, c j * (g.w158275 j).indicator 1 μ = c i := by
  rw [Finset.sum_eq_single i]
  · simp [Set.indicator_of_mem hμ]
  · intro j _ hj
    have : μ ∉ g.w158275 j := fun h => hj (w458670 h hμ)
    simp [Set.indicator_of_notMem this]
  · intro h
    exact absurd (Finset.mem_range.mpr hi) h

private theorem w097855 (g : w566519) (c : ℕ → ℝ) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.w158275 i) :
    ∑ j ∈ Finset.range g.K, c j * (g.w158275 j).indicator 1 μ = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  simp [Set.indicator_of_notMem (hμ j (Finset.mem_range.mp hj))]

private theorem v088177.w714911 {g : w566519} (S : v088177 g) {i : ℕ} (hi : i < g.K) {μ : ℝ}
    (hμ : μ ∈ g.w158275 i) : S.w454197 μ = S.f i := by
  unfold v088177.w454197
  exact w854255 g (fun j => (S.f j : ℝ)) hi hμ

private theorem v088177.w741598 {g : w566519} (S : v088177 g) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.w158275 i) :
    S.w454197 μ = 0 := by
  unfold v088177.w454197
  exact w097855 g (fun j => (S.f j : ℝ)) hμ

private theorem v088177.w661404 {g : w566519} (S : v088177 g) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.w158275 i) :
    S.w870903 μ = 0 := by
  unfold v088177.w870903
  exact w097855 g (fun j => (S.φ j : ℝ)) hμ

private theorem v088177.w743494 {g : w566519} (S : v088177 g) (μ : ℝ) : 0 ≤ S.w454197 μ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

private theorem v088177.w129376 {g : w566519} (S : v088177 g) (μ : ℝ) : 0 ≤ S.w870903 μ ∧ S.w870903 μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.w158275 i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [S.w846963 hi hμ]
    exact ⟨NNReal.coe_nonneg _, by exact_mod_cast S.w438614 i⟩
  · push Not at h
    rw [S.w661404 h]
    exact ⟨le_rfl, zero_le_one⟩

private theorem v088177.w296635 {g : w566519} (S : v088177 g) : Measurable S.w454197 := by
  unfold v088177.w454197
  exact Finset.measurable_sum _ fun _ _ => measurable_const.mul (measurable_one.indicator measurableSet_Ioc)

private theorem v088177.w369193 {g : w566519} (S : v088177 g) : Measurable S.w870903 := by
  unfold v088177.w870903
  exact Finset.measurable_sum _ fun _ _ => measurable_const.mul (measurable_one.indicator measurableSet_Ioc)

private theorem v088177.w391820 {g : w566519} (S : v088177 g) (hφ : ∀ i, S.φ i = 1) {s : ℝ} (hs : 0 ≤ s)
    (μ : ℝ) : S.w870903 μ * min (S.w454197 μ * μ) s = min (S.w454197 μ * μ) s := by
  by_cases h : ∃ i < g.K, μ ∈ g.w158275 i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [S.w846963 hi hμ, hφ i]
    simp
  · push Not at h
    rw [S.w661404 h, S.w741598 h]
    simp [min_eq_left hs]

private theorem v088177.w363170 {g : w566519} (S : v088177 g) {s : ℝ} (hs : 0 ≤ s) (c : ℝ) :
    IntegrableOn (fun μ => S.w870903 μ * min (S.w454197 μ * μ) s / μ) (Set.Ioi c) := by
  have hmeas : Measurable (fun μ => S.w870903 μ * min (S.w454197 μ * μ) s / μ) :=
    (S.w369193.mul ((S.w296635.mul measurable_id).min measurable_const)).div measurable_id
  have hind : (fun μ => S.w870903 μ * min (S.w454197 μ * μ) s / μ) =
      (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator
        (fun μ => S.w870903 μ * min (S.w454197 μ * μ) s / μ) := by
    funext μ
    by_cases hμ : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
    · rw [Set.indicator_of_mem hμ]
    · rw [Set.indicator_of_notMem hμ]
      have : ∀ i < g.K, μ ∉ g.w158275 i := fun i hi h => hμ (w231807 hi h)
      rw [S.w661404 this, zero_mul, zero_div]
  have hon : IntegrableOn (fun μ => S.w870903 μ * min (S.w454197 μ * μ) s / μ)
      (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))) := by
    refine Measure.integrableOn_of_bounded (M := s / g.β) measure_Ioc_lt_top.ne
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with μ hμ
    have hμ0 : 0 < μ := g.w751549.trans hμ.1
    obtain ⟨h0, h1⟩ := S.w129376 μ
    have hm0 : 0 ≤ min (S.w454197 μ * μ) s := le_min (mul_nonneg (S.w743494 μ) hμ0.le) hs
    have hm1 : min (S.w454197 μ * μ) s ≤ s := min_le_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg h0 hm0) hμ0.le)]
    calc S.w870903 μ * min (S.w454197 μ * μ) s / μ ≤ s / μ := by
          apply div_le_div_of_nonneg_right _ hμ0.le
          nlinarith
      _ ≤ s / g.β := div_le_div_of_nonneg_left hs g.w751549 hμ.1.le
  rw [hind]
  exact (hon.integrable_indicator measurableSet_Ioc).integrableOn

private theorem v088177.w024979 {g : w566519} (S : v088177 g) {s μ : ℝ} (hs : 0 ≤ s) (hμ : 0 < μ) :
    0 ≤ S.w870903 μ * min (S.w454197 μ * μ) s / μ :=
  div_nonneg (mul_nonneg (S.w129376 μ).1 (le_min (mul_nonneg (S.w743494 μ) hμ.le) hs)) hμ.le

private theorem v298554.w739134 {g : w566519} {L : ℕ} (t : v298554 g L) {j : ℕ} {μ : ℝ} (hμ : μ ∈ g.w158275 j) :
    t.w024352 μ = t.w785716 j := by
  unfold v298554.w024352
  split_ifs with hle
  · exact absurd hle (not_le.mpr (w482344 hμ))
  by_cases hj : j < g.K
  · exact w854255 g (fun i => (t.w785716 i : ℝ)) hj hμ
  · rw [w097855 g _ (fun i hi h => hj (by rwa [w458670 h hμ] at hi)),
      t.zero j (not_lt.mp hj)]
    simp

theorem w304968 {g : w566519} {L : ℕ} (w785716 : v298554 g L) {iA w563421 : ℕ} (hK : g.K ≤ 2 * L) (hL : L ≤ iA)
    (w050955 : iA ≤ w563421) (htA : w563421 ≤ g.K) (h1 : ∀ i, iA ≤ i → i < w563421 → w785716.w785716 i = 1) (h0 : ∀ i, w563421 ≤ i → w785716.w785716 i = 0)
    {r m c M j₀ vr a top : ℝ} {F : ℝ → ℝ} (hD : w286504 r w785716.n F w785716.w024352 m c M j₀ vr a top)
    (w012822 : vr = Real.exp (L * g.η)) (w095346 : j₀ = g.β * vr) (hH : r * a = g.β * Real.exp (w563421 * g.η))
    {P : ℕ} (hP : 2 ≤ P) (w767865 : 4 * (r * a) / P ≤ g.β * Real.exp (iA * g.η)) {s ϑ : ℝ} (w370961 : 0 ≤ ϑ)
    (hs : s = depth F w785716.w024352 j₀ vr (r * a / P) ∨ (s = 0 ∧ depth F w785716.w024352 j₀ vr (r * a / P) ≤ ϑ)) :
    (∫ μ in Set.Ioc 0 (r * a / P), depth F w785716.w024352 j₀ vr μ / μ) -
        4 * w785716.n * (g.β * Real.exp (iA * g.η)) / P - ϑ * Real.log (r * a / g.β) -
        4 * g.η * s * (g.K * g.η) ≤
      (g.w368565 iA w563421).w464261 (r * a) s P + (w785716.w924992 iA).w464261 (g.β * Real.exp (iA * g.η)) s P -
        s * Real.log P := by
  have hβ := g.w751549
  have hη := g.w890138
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have w740734 : 0 < r * a := by rw [hH]; positivity
  have hs0 : 0 ≤ s := by
    rcases hs with hs | ⟨hs, _⟩
    · rw [hs]; exact (w686001 hD (div_pos w740734 hP0)).1
    · rw [hs]
  have w354342 : ∀ x y : ℕ, x ≤ y → g.β * Real.exp (x * g.η) ≤ g.β * Real.exp (y * g.η) := fun x y hxy =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hxy) hη.le))
      hβ.le
  have w524057 : ∀ i < g.K, ∀ μ ∈ g.w158275 i,
      (w785716.w924992 iA).w454197 μ = if i < iA then (w785716.w721853 i : ℝ) else 0 := by
    intro i hi μ hμ
    rw [v088177.w714911 _ hi hμ]
    by_cases h' : i < iA <;> simp [v298554.w924992, h']
  have w860469 : ∀ i < g.K, ∀ μ ∈ g.w158275 i,
      (g.w368565 iA w563421).w454197 μ = if iA ≤ i ∧ i < w563421 then (1 : ℝ) else 0 := by
    intro i hi μ hμ
    rw [v088177.w714911 _ hi hμ]
    by_cases h' : iA ≤ i ∧ i < w563421 <;> simp [w566519.w368565, h']
  have hn1 : iA < w563421 → (1 : ℝ) ≤ w785716.n := by
    intro hlt
    have e2 : w785716.w785716 iA ≤ w785716.w785716 0 := w785716.anti (Nat.zero_le iA)
    rw [h1 iA le_rfl hlt] at e2
    show (1 : ℝ) ≤ (w785716.w785716 0 : ℝ)
    exact_mod_cast e2
  have w404670 : ∀ μ, μ ≤ g.β * Real.exp (iA * g.η) → (g.w368565 iA w563421).w454197 μ = 0 := by
    intro μ hμ
    by_cases h' : ∃ i < g.K, μ ∈ g.w158275 i
    · obtain ⟨i, hi, w494011⟩ := h'
      rw [w860469 i hi μ w494011, if_neg]
      rintro ⟨hi1, -⟩
      have hlo : g.β * Real.exp (i * g.η) < μ := by
        simp only [w566519.w158275, Set.mem_Ioc] at w494011
        exact w494011.1
      linarith [w354342 iA i hi1]
    · push Not at h'
      exact v088177.w741598 _ h'
  have w857782 : ∀ μ ∈ Set.Ioc (g.β * Real.exp (iA * g.η)) (r * a), (g.w368565 iA w563421).w454197 μ = 1 ∧
      (w785716.w924992 iA).w454197 μ = 0 := by
    rintro μ ⟨hlo, hhi⟩
    obtain ⟨i, hi1, w264240, w494011⟩ := w915471 g hlo (hhi.trans_eq hH)
    have w838541 : i < g.K := by omega
    rw [w860469 i w838541 μ w494011, w524057 i w838541 μ w494011]
    simp [not_lt.mpr hi1, hi1, w264240]
  have w029106 : ∀ μ, 0 ≤ (w785716.w924992 iA).w454197 μ + (g.w368565 iA w563421).w454197 μ := fun μ =>
    add_nonneg (v088177.w743494 _ μ) (v088177.w743494 _ μ)
  have w044520 : ∀ μ, (w785716.w924992 iA).w454197 μ + (g.w368565 iA w563421).w454197 μ ≤ w785716.n := by
    intro μ
    by_cases h' : ∃ i < g.K, μ ∈ g.w158275 i
    · obtain ⟨i, hi, w494011⟩ := h'
      rw [w524057 i hi μ w494011, w860469 i hi μ w494011]
      have w633877 : (w785716.w721853 i : ℝ) ≤ w785716.n := by
        show (w785716.w721853 i : ℝ) ≤ (w785716.w785716 0 : ℝ)
        exact_mod_cast (Nat.sub_le _ _).trans (w785716.anti (Nat.zero_le i))
      by_cases hi' : i < iA
      · rw [if_pos hi', if_neg (by omega), add_zero]
        exact w633877
      · rw [if_neg hi', zero_add]
        split_ifs with h''
        · exact hn1 (by omega)
        · exact Nat.cast_nonneg _
    · push Not at h'
      rw [v088177.w741598 _ h', v088177.w741598 _ h', add_zero]
      exact Nat.cast_nonneg _
  have hfm : Measurable fun μ => (w785716.w924992 iA).w454197 μ + (g.w368565 iA w563421).w454197 μ :=
    (v088177.w296635 _).add (v088177.w296635 _)
  have w509041 : ∀ μ < g.β, (w785716.w924992 iA).w454197 μ + (g.w368565 iA w563421).w454197 μ = 0 := by
    intro μ hμ
    have h' : ∀ i < g.K, μ ∉ g.w158275 i := fun i _ h => absurd (w482344 h) (not_lt.mpr hμ.le)
    rw [v088177.w741598 _ h', v088177.w741598 _ h', add_zero]
  have hf1 : ∀ μ ∈ Set.Ioc (g.β * Real.exp (iA * g.η)) (r * a),
      (w785716.w924992 iA).w454197 μ + (g.w368565 iA w563421).w454197 μ = 1 := by
    intro μ hμ
    rw [(w857782 μ hμ).1, (w857782 μ hμ).2, zero_add]
  have w486942 : ∀ μ ∈ Set.Ioc 0 (r * a), 0 ≤ depth F w785716.w024352 j₀ vr μ ∧
      depth F w785716.w024352 j₀ vr μ ≤ μ * ((w785716.w924992 iA).w454197 μ + (g.w368565 iA w563421).w454197 μ) := by
    rintro μ ⟨hμ0, w219676⟩
    refine ⟨(w686001 hD hμ0).1, (w841672 hD ⟨hμ0, w219676⟩).trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ hμ0.le
    by_cases hμβ : μ ≤ g.β
    · have hTμ : w785716.w024352 μ = w785716.n := by
        unfold v298554.w024352
        rw [if_pos hμβ]
        rfl
      have w933533 : w785716.w024352 (vr * μ) = w785716.n := by
        by_cases w573381 : vr * μ ≤ g.β
        · unfold v298554.w024352; rw [if_pos w573381]; rfl
        · have hv' : vr * μ ≤ g.β * Real.exp (L * g.η) := by
            rw [w012822]
            nlinarith [Real.exp_pos (L * g.η)]
          obtain ⟨j, -, w005394, hj⟩ := w915471 g (a := 0) (b := L) (by simpa using not_le.mp w573381) hv'
          rw [v298554.w739134 w785716 hj, w785716.flat j w005394]
          rfl
      rw [hTμ, w933533, sub_self]
      exact w029106 μ
    · obtain ⟨i, -, hi, w494011⟩ := w915471 g (a := 0) (b := w563421) (by simpa using not_le.mp hμβ)
        (w219676.trans_eq hH)
      have w838541 : i < g.K := by omega
      rw [v298554.w739134 w785716 w494011, w012822, v298554.w739134 w785716 (w637409 L w494011), w524057 i w838541 μ w494011,
        w860469 i w838541 μ w494011]
      by_cases w323635 : i < iA
      · rw [if_pos w323635, if_neg (by omega), add_zero]; unfold v298554.w721853
        rw [Nat.cast_sub (w785716.anti (Nat.le_add_right i L))]
      · rw [if_neg w323635, if_pos ⟨not_lt.mp w323635, hi⟩, h1 i (not_lt.mp w323635) hi, h0 (i + L) (by omega)]
        norm_num
  have w893207 : g.β ≤ r * a := by
    rw [hH]; exact le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
  have w386711 : g.β * Real.exp (iA * g.η) ≤ r * a := by rw [hH]; exact w354342 iA w563421 w050955
  have w047994 := w433398 (f := fun μ => (w785716.w924992 iA).w454197 μ + (g.w368565 iA w563421).w454197 μ)
    (de := depth F w785716.w024352 j₀ vr) (n := (w785716.n : ℝ)) (β := g.β) (h := g.β * Real.exp (iA * g.η))
    (H := r * a) (P := (P : ℝ)) (s := s) (ϑ := ϑ) w029106 w044520 hfm w509041 hf1 (w474782 hD) w486942 hβ w893207
    (by positivity) w386711 hP2 w767865 w370961 hs
  beta_reduce at w047994
  have hI1 : (∫ μ in Set.Ioc (4 * (g.β * Real.exp (iA * g.η)) / P) (g.β * Real.exp (iA * g.η)),
        min (μ * ((w785716.w924992 iA).w454197 μ + (g.w368565 iA w563421).w454197 μ)) s / μ) ≤
      ∫ μ in Set.Ioi (4 * (g.β * Real.exp (iA * g.η)) / P),
        (w785716.w924992 iA).w870903 μ * min ((w785716.w924992 iA).w454197 μ * μ) s / μ := by
    rw [setIntegral_congr_fun measurableSet_Ioc
      (g := fun μ => (w785716.w924992 iA).w870903 μ * min ((w785716.w924992 iA).w454197 μ * μ) s / μ)]
    · apply setIntegral_mono_set (v088177.w363170 _ hs0 _) _ Set.Ioc_subset_Ioi_self.eventuallyLE
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ hμ
      exact v088177.w024979 _ hs0 (lt_of_le_of_lt (by positivity) hμ)
    · intro μ hμ
      simp only
      rw [w404670 μ hμ.2, add_zero, v088177.w391820 _ (fun _ => rfl) hs0, mul_comm]
  have hI2 : (∫ μ in Set.Ioc (g.β * Real.exp (iA * g.η)) (r * a), min μ s / μ) ≤
      ∫ μ in Set.Ioi (4 * (r * a) / P), (g.w368565 iA w563421).w870903 μ * min ((g.w368565 iA w563421).w454197 μ * μ) s / μ := by
    rw [setIntegral_congr_fun measurableSet_Ioc
      (g := fun μ => (g.w368565 iA w563421).w870903 μ * min ((g.w368565 iA w563421).w454197 μ * μ) s / μ)]
    · have hsub : Set.Ioc (g.β * Real.exp (iA * g.η)) (r * a) ⊆ Set.Ioi (4 * (r * a) / P) :=
        fun μ hμ => lt_of_le_of_lt w767865 hμ.1
      apply setIntegral_mono_set (v088177.w363170 _ hs0 _) _ hsub.eventuallyLE
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ hμ
      exact v088177.w024979 _ hs0 (lt_of_le_of_lt (by positivity) hμ)
    · intro μ hμ
      simp only
      rw [v088177.w391820 _ (fun _ => rfl) hs0, (w857782 μ hμ).1, one_mul]
  have w979360 := (w785716.w924992 iA).w314244 (hi := g.β * Real.exp (iA * g.η)) (P := P) hs0 (by omega)
    (by positivity)
  have G2 := (g.w368565 iA w563421).w314244 (hi := r * a) (P := P) hs0 (by omega) w740734.le
  linarith

end w883580
