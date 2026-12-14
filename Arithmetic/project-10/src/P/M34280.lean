module
public import P.M95141

namespace w387988

open WeierstrassCurve Filter Topology Real

section Substitution

variable (W : WeierstrassCurve ℚ) (v : ℚ)

private def w325291 : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, -27 * W.c₄ / v ^ 4, -54 * W.c₆ / v ^ 6⟩

private def w386246 (x : ℚ) : ℚ := (36 * x + 3 * W.b₂) / v ^ 2

private def w869973 (x y : ℚ) : ℚ := 108 * (2 * y + W.a₁ * x + W.a₃) / v ^ 3

variable {W v}

private lemma w913795 {c a b : ℚ} (hc : c ≠ 0) (h : a = c * b) : a = 0 ↔ b = 0 := by
  rw [h, mul_eq_zero, or_iff_right hc]

private lemma w565413 (w573381 : v ≠ 0) (x y : ℚ) :
    (w325291 W v).toAffine.Equation (w386246 W v x) (w869973 W v x y) ↔
      W.toAffine.Equation x y := by
  rw [Affine.equation_iff', Affine.equation_iff']
  refine w913795 (c := 46656 / v ^ 6) (by positivity) ?_
  simp only [w325291, w386246, w869973, c₄, c₆, b₂, b₄, b₆]
  field_simp
  ring

private lemma w142241 (w573381 : v ≠ 0) (x y : ℚ) :
    (w325291 W v).toAffine.Nonsingular (w386246 W v x) (w869973 W v x y) ↔
      W.toAffine.Nonsingular x y := by
  rw [Affine.nonsingular_iff', Affine.nonsingular_iff', w565413 w573381]
  refine and_congr_right fun _ => ?_
  have hX : (w325291 W v).a₁ * w869973 W v x y -
      (3 * w386246 W v x ^ 2 + 2 * (w325291 W v).a₂ * w386246 W v x +
        (w325291 W v).a₄) =
      648 / v ^ 4 * (2 * (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) -
        W.a₁ * (2 * y + W.a₁ * x + W.a₃)) := by
    simp only [w325291, w386246, w869973, c₄, b₂, b₄]
    field_simp
    ring
  have hY : 2 * w869973 W v x y + (w325291 W v).a₁ * w386246 W v x +
      (w325291 W v).a₃ = 216 / v ^ 3 * (2 * y + W.a₁ * x + W.a₃) := by
    simp only [w325291, w869973]
    field_simp
    ring
  have h4 : (648 : ℚ) / v ^ 4 ≠ 0 := by positivity
  have h3 : (216 : ℚ) / v ^ 3 ≠ 0 := by positivity
  rw [hX, hY, ← not_iff_not, not_or, not_or, not_not, not_not, not_not, not_not,
    mul_eq_zero, mul_eq_zero, or_iff_right h4, or_iff_right h3]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1 / 2 + W.a₁ * h2 / 2, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination 2 * h1 - W.a₁ * h2, h2⟩

private lemma w432002 (w573381 : v ≠ 0) (x₁ x₂ : ℚ) :
    w386246 W v x₁ - w386246 W v x₂ = 36 / v ^ 2 * (x₁ - x₂) := by
  simp only [w386246]
  field_simp
  ring

private lemma w669531 (w573381 : v ≠ 0) {x₁ x₂ : ℚ} :
    w386246 W v x₁ = w386246 W v x₂ ↔ x₁ = x₂ := by
  rw [← sub_eq_zero, w432002 w573381, mul_eq_zero, or_iff_right (by positivity), sub_eq_zero]

private lemma w146808 (w573381 : v ≠ 0) (x y₁ y₂ : ℚ) :
    w869973 W v x y₁ -
        (w325291 W v).toAffine.negY (w386246 W v x) (w869973 W v x y₂) =
      216 / v ^ 3 * (y₁ - W.toAffine.negY x y₂) := by
  simp only [Affine.negY, w325291, w869973]
  field_simp
  ring

private lemma w492655 (w573381 : v ≠ 0) {x₁ x₂ y₁ y₂ : ℚ} :
    (w386246 W v x₁ = w386246 W v x₂ ∧ w869973 W v x₁ y₁ =
        (w325291 W v).toAffine.negY (w386246 W v x₂) (w869973 W v x₂ y₂)) ↔
      (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂) := by
  rw [w669531 w573381]
  refine ⟨fun ⟨hx, hy⟩ => ⟨hx, ?_⟩, fun ⟨hx, hy⟩ => ⟨hx, ?_⟩⟩ <;> subst hx
  · rwa [← sub_eq_zero, w146808 w573381, mul_eq_zero, or_iff_right (by positivity),
      sub_eq_zero] at hy
  · rw [← sub_eq_zero, w146808 w573381, hy, sub_self, mul_zero]

private lemma w611014 (w573381 : v ≠ 0) {x₁ x₂ y₁ y₂ : ℚ} (h₁ : W.toAffine.Equation x₁ y₁)
    (h₂ : W.toAffine.Equation x₂ y₂) (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    (w325291 W v).toAffine.slope (w386246 W v x₁) (w386246 W v x₂)
        (w869973 W v x₁ y₁) (w869973 W v x₂ y₂) =
      3 * (2 * W.toAffine.slope x₁ x₂ y₁ y₂ + W.a₁) / v := by
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W.toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
    have hy' : w869973 W v x₁ y₁ ≠
        (w325291 W v).toAffine.negY (w386246 W v x₂) (w869973 W v x₂ y₂) :=
      fun h => hxy ((w492655 w573381).1 ⟨(w669531 w573381).2 hx, h⟩)
    have w315725 : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
    subst hx w315725
    have hD : 2 * y₁ + W.a₁ * x₁ + W.a₃ ≠ 0 := by
      intro h
      apply hy
      simp only [Affine.negY]
      linear_combination h
    rw [Affine.slope_of_Y_ne rfl hy, Affine.slope_of_Y_ne rfl hy']
    have e1 : y₁ - W.toAffine.negY x₁ y₁ = 2 * y₁ + W.a₁ * x₁ + W.a₃ := by
      simp only [Affine.negY]
      ring
    have e2 : w869973 W v x₁ y₁ -
        (w325291 W v).toAffine.negY (w386246 W v x₁) (w869973 W v x₁ y₁) =
        216 / v ^ 3 * (2 * y₁ + W.a₁ * x₁ + W.a₃) := by
      rw [w146808 w573381, e1]
    rw [e1, e2]
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) /
        (2 * y₁ + W.a₁ * x₁ + W.a₃) = ℓ := ⟨_, rfl⟩
    have w534591 := (div_eq_iff hD).1 hℓ
    have hden : 216 / v ^ 3 * (2 * y₁ + W.a₁ * x₁ + W.a₃) ≠ 0 := mul_ne_zero (by positivity) hD
    rw [hℓ, div_eq_iff hden]
    simp only [w325291, w386246, c₄, b₂, b₄]
    linear_combination (1296 / v ^ 4) * w534591
  · have hx' : w386246 W v x₁ ≠ w386246 W v x₂ :=
      fun h => hx ((w669531 w573381).1 h)
    rw [Affine.slope_of_X_ne hx, Affine.slope_of_X_ne hx']
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
    rw [w432002 w573381]
    simp only [w869973]
    field_simp
    ring

private lemma w004749 (w573381 : v ≠ 0) (x₁ x₂ ℓ : ℚ) :
    (w325291 W v).toAffine.addX (w386246 W v x₁) (w386246 W v x₂)
        (3 * (2 * ℓ + W.a₁) / v) = w386246 W v (W.toAffine.addX x₁ x₂ ℓ) := by
  simp only [Affine.addX, w325291, w386246, b₂]
  field_simp
  ring

private lemma w529605 (w573381 : v ≠ 0) (x₁ x₂ y₁ ℓ : ℚ) :
    (w325291 W v).toAffine.addY (w386246 W v x₁) (w386246 W v x₂)
        (w869973 W v x₁ y₁) (3 * (2 * ℓ + W.a₁) / v) =
      w869973 W v (W.toAffine.addX x₁ x₂ ℓ) (W.toAffine.addY x₁ x₂ y₁ ℓ) := by
  simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, w325291,
    w386246, w869973, b₂]
  field_simp
  ring

private noncomputable def w663972 (w573381 : v ≠ 0) :
    W.toAffine.Point → (w325291 W v).toAffine.Point
  | .zero => .zero
  | .some x y h =>
    .some (w386246 W v x) (w869973 W v x y) ((w142241 w573381 x y).2 h)

private noncomputable def w783593 (w573381 : v ≠ 0) :
    W.toAffine.Point →+ (w325291 W v).toAffine.Point where
  toFun := w663972 w573381
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
    · have h' := (w492655 w573381).2 hxy
      rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
      exact (Affine.Point.add_of_Y_eq h'.1 h'.2).symm
    · have h' := fun h => hxy ((w492655 (v := v) w573381).1 h)
      rw [Affine.Point.add_some hxy]
      simp only [w663972]
      rw [Affine.Point.add_some h', Affine.Point.some.injEq, w611014 w573381 h₁.1 h₂.1 hxy,
        w004749 w573381, w529605 w573381]
      exact ⟨rfl, rfl⟩

private lemma w908805 (w573381 : v ≠ 0) {x y : ℚ} (h : W.toAffine.Nonsingular x y) :
    w783593 w573381 (.some x y h) =
      .some (w386246 W v x) (w869973 W v x y) ((w142241 w573381 x y).2 h) :=
  rfl

private lemma w328646 (w573381 : v ≠ 0) : Function.Bijective (w783593 (W := W) w573381) := by
  refine ⟨?_, ?_⟩
  · rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
    · rfl
    · exact absurd h (by rw [w908805]; exact fun h => nomatch h)
    · exact absurd h (by rw [w908805]; exact fun h => nomatch h)
    · rw [w908805, w908805, Affine.Point.some.injEq] at h
      obtain ⟨hx, hy⟩ := h
      obtain rfl := (w669531 w573381).1 hx
      have hy' : y₁ = y₂ := by
        simp only [w869973] at hy
        field_simp at hy
        linarith
      subst hy'
      rfl
  · rintro (_ | ⟨x', y', h'⟩)
    · exact ⟨.zero, rfl⟩
    · obtain ⟨x, rfl⟩ : ∃ x, w386246 W v x = x' :=
        ⟨(v ^ 2 * x' - 3 * W.b₂) / 36, by simp only [w386246]; field_simp; ring⟩
      obtain ⟨y, rfl⟩ : ∃ y, w869973 W v x y = y' :=
        ⟨(v ^ 3 * y' / 108 - W.a₁ * x - W.a₃) / 2, by simp only [w869973]; field_simp; ring⟩
      exact ⟨.some x y ((w142241 w573381 x y).1 h'), rfl⟩

end Substitution

section w075803

open Height

private lemma w834815 (a b x : ℚ) :
    logHeight₁ (a * x + b) ≤
      logHeight₁ x + (totalWeight ℚ * Real.log 2 + logHeight₁ a + logHeight₁ b) := by
  have h1 := logHeight₁_add_le (a * x) b
  have h2 := logHeight₁_mul_le a x
  linarith

variable {W : WeierstrassCurve ℚ} {v : ℚ}

private lemma w711588 (w573381 : v ≠ 0) :
    ∃ K : ℝ, ∀ P : W.toAffine.Point, |(w783593 w573381 P).naiveHeight - P.naiveHeight| ≤ K := by
  set K₁ := totalWeight ℚ * Real.log 2 + logHeight₁ (36 / v ^ 2) + logHeight₁ (3 * W.b₂ / v ^ 2)
  set K₂ := totalWeight ℚ * Real.log 2 + logHeight₁ (v ^ 2 / 36) + logHeight₁ (-W.b₂ / 12)
  have hK₂ : 0 ≤ K₂ := by
    have := zero_le_logHeight₁ (v ^ 2 / 36)
    have := zero_le_logHeight₁ (-W.b₂ / 12)
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (totalWeight ℚ)) (Real.log_pos
      (by norm_num : (1 : ℝ) < 2)).le
    linarith
  refine ⟨max K₁ K₂, ?_⟩
  rintro (_ | ⟨x, y, h⟩)
  · change |(0 : (w325291 W v).toAffine.Point).naiveHeight -
      (0 : W.toAffine.Point).naiveHeight| ≤ _
    rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.naiveHeight_eq_logHeight₁,
      Affine.Point.xRep_zero, Affine.Point.xRep_zero]
    simpa using le_max_of_le_right hK₂
  · rw [w908805, Affine.Point.naiveHeight_eq_logHeight₁,
      Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some, Affine.Point.xRep_some]
    simp only [Matrix.cons_val_zero]
    have e1 : w386246 W v x = 36 / v ^ 2 * x + 3 * W.b₂ / v ^ 2 := by
      simp only [w386246]
      ring
    have e2 : x = v ^ 2 / 36 * w386246 W v x + -W.b₂ / 12 := by
      simp only [w386246]
      field_simp
      ring
    have h1 := w834815 (36 / v ^ 2) (3 * W.b₂ / v ^ 2) x
    have h2 := w834815 (v ^ 2 / 36) (-W.b₂ / 12) (w386246 W v x)
    rw [← e1] at h1
    rw [← e2] at h2
    rw [abs_sub_le_iff]
    constructor
    · linarith [le_max_left K₁ K₂]
    · linarith [le_max_right K₁ K₂]

private lemma w752395 (w573381 : v ≠ 0) (W' : WeierstrassCurve ℚ)
    (hW' : W' = w325291 W v) :
    ∃ (e : W.toAffine.Point ≃+ W'.toAffine.Point) (K : ℝ),
      ∀ P, |(e P).naiveHeight - P.naiveHeight| ≤ K := by
  subst hW'
  obtain ⟨K, hK⟩ := w711588 (W := W) w573381
  exact ⟨AddEquiv.ofBijective (w783593 w573381) (w328646 w573381), K, hK⟩

end w075803

private lemma w556998 {f g : ℕ → ℝ} {K L : ℝ} (hK : ∀ m, |g m - f m| ≤ K)
    (hg : Tendsto (fun m => g m / 4 ^ m) atTop (𝓝 L)) :
    Tendsto (fun m => f m / 4 ^ m) atTop (𝓝 L) := by
  have h0 : Tendsto (fun m : ℕ => K / (4 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hd : Tendsto (fun m => (g m - f m) / 4 ^ m) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m => ?_) h0
    have w944681 : (0 : ℝ) < 4 ^ m := pow_pos (by norm_num) m
    rw [Real.norm_eq_abs, abs_div, abs_of_pos w944681]
    exact div_le_div_of_nonneg_right (hK m) w944681.le
  have := hg.sub hd
  simp only [sub_zero] at this
  refine this.congr fun m => ?_
  ring

private lemma w583563 (w159613 : w880273) (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hW : w588313 W) (w : ℕ) (hw : 0 < w) (h4 : (w : ℤ) ^ 4 ∣ 27 * W.c₄)
    (w911673 : (w : ℤ) ^ 6 ∣ 54 * W.c₆) : w ≤ 36 := by
  obtain ⟨d, hd⟩ := Nat.gcd_dvd_left w 6
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_right w 6
  have hg : 0 < Nat.gcd w 6 := Nat.gcd_pos_of_pos_right w (by norm_num : 0 < 6)
  have hcop : Nat.Coprime d k := by
    have := Nat.coprime_div_gcd_div_gcd (m := w) (n := 6) hg
    have e1 : w / Nat.gcd w 6 = d :=
      Nat.div_eq_of_eq_mul_left hg (by rw [mul_comm]; exact hd)
    have e2 : 6 / Nat.gcd w 6 = k :=
      Nat.div_eq_of_eq_mul_left hg (by rw [mul_comm]; exact hk)
    rwa [e1, e2] at this
  have w579870 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h, mul_zero] at hd
      omega
    · exact h
  have w101753 : ((Nat.gcd w 6 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hwz : (w : ℤ) = (Nat.gcd w 6 : ℤ) * d := by exact_mod_cast hd
  have w251741 : (6 : ℤ) = (Nat.gcd w 6 : ℤ) * k := by exact_mod_cast hk
  have hcz : IsCoprime (d : ℤ) (k : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have w780940 : (d : ℤ) ^ 4 ∣ W.c₄ := by
    have : (w : ℤ) ^ 4 ∣ 6 ^ 4 * W.c₄ := h4.trans ⟨48, by ring⟩
    rw [hwz, w251741, mul_pow, mul_pow, mul_assoc] at this
    exact (hcz.pow (m := 4) (n := 4)).dvd_of_dvd_mul_left
      ((mul_dvd_mul_iff_left (pow_ne_zero 4 w101753)).1 this)
  have w004968 : (d : ℤ) ^ 6 ∣ W.c₆ := by
    have : (w : ℤ) ^ 6 ∣ 6 ^ 6 * W.c₆ := w911673.trans ⟨864, by ring⟩
    rw [hwz, w251741, mul_pow, mul_pow, mul_assoc] at this
    exact (hcz.pow (m := 6) (n := 6)).dvd_of_dvd_mul_left
      ((mul_dvd_mul_iff_left (pow_ne_zero 6 w101753)).1 this)
  have w471848 : d ≤ 6 := w159613 W hΔ hW d w579870 w780940 w004968
  have w444282 : Nat.gcd w 6 ≤ 6 := Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right w 6)
  rw [hd]
  calc Nat.gcd w 6 * d ≤ 6 * 6 := Nat.mul_le_mul w444282 w471848
    _ = 36 := by norm_num

private lemma w602371 : ∃ c : ℝ, 0 < c ∧ ∀ X M : ℝ, 1 ≤ X → X ≤ 36 ^ 12 * M →
    c * Real.log X ≤ Real.log (max M 2) := by
  obtain ⟨N, w902749⟩ : ∃ N : ℝ, N = 36 ^ 12 := ⟨_, rfl⟩
  have hN : 2 ≤ N := by rw [w902749]; norm_num
  have w587115 : 0 < Real.log N := Real.log_pos (by linarith)
  have w203211 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w287166 : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN
  refine ⟨Real.log 2 / (2 * Real.log N), by positivity, fun X M hX w540962 => ?_⟩
  rw [← w902749] at w540962
  have hc : Real.log 2 / (2 * Real.log N) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 / 2 * (2 * Real.log N) = Real.log N := by ring
    linarith
  have w345303 : 0 ≤ Real.log X := Real.log_nonneg hX
  have w188816 : Real.log 2 ≤ Real.log (max M 2) := Real.log_le_log (by norm_num) (le_max_right _ _)
  rcases le_or_gt X (N ^ 2) with w740289 | w657095
  · have : Real.log X ≤ 2 * Real.log N := by
      calc Real.log X ≤ Real.log (N ^ 2) := Real.log_le_log (by linarith) w740289
        _ = 2 * Real.log N := by rw [Real.log_pow]; push_cast; ring
    calc Real.log 2 / (2 * Real.log N) * Real.log X
        ≤ Real.log 2 / (2 * Real.log N) * (2 * Real.log N) := by gcongr
      _ = Real.log 2 := by field_simp
      _ ≤ _ := w188816
  · have w128625 : 0 < N := by linarith
    have hM : X / N ≤ M := by   rw [div_le_iff₀ w128625]; linarith
    have w613879 : 0 < X / N := by positivity
    have h1 : Real.log X - Real.log N ≤ Real.log (max M 2) := by
      rw [← Real.log_div (by linarith) w128625.ne']
      exact Real.log_le_log w613879 (hM.trans (le_max_left _ _))
    have h2 : 2 * Real.log N <  Real.log X := by
      calc 2 * Real.log N = Real.log (N ^ 2) := by rw [Real.log_pow]; push_cast; ring
        _ < Real.log X := Real.log_lt_log (by positivity) w657095
    calc Real.log 2 / (2 * Real.log N) * Real.log X ≤ 1 / 2 * Real.log X := by gcongr
      _ ≤ _ := by linarith

public theorem w216172 : w137700 := by
  intro w159613 w942388
  obtain ⟨c, hc, hsize⟩ := w602371
  refine ⟨c, hc, fun W hΔ hW => ?_⟩
  have hbound := w583563 w159613 W hΔ hW
  have hP1 : ((1 : ℕ) : ℤ) ^ 4 ∣ 27 * W.c₄ ∧ ((1 : ℕ) : ℤ) ^ 6 ∣ 54 * W.c₆ := by simp
  obtain ⟨w265392, w911930⟩ := Nat.findGreatest_spec
    (P := fun u : ℕ => (u : ℤ) ^ 4 ∣ 27 * W.c₄ ∧ (u : ℤ) ^ 6 ∣ 54 * W.c₆) (m := 1) (n := 36)
    (by norm_num) hP1
  set u := Nat.findGreatest
    (fun u : ℕ => (u : ℤ) ^ 4 ∣ 27 * W.c₄ ∧ (u : ℤ) ^ 6 ∣ 54 * W.c₆) 36 with w428303
  have hu1 : 1 ≤ u := Nat.le_findGreatest (by norm_num) hP1
  have w904397 : u ≤ 36 := Nat.findGreatest_le 36
  obtain ⟨a, ha⟩ := w265392
  obtain ⟨b, hb⟩ := w911930
  have w573381 : (u : ℚ) ≠ 0 := by
    have : (0 : ℚ) < u := by exact_mod_cast hu1
    exact this.ne'
  have haq : (27 : ℚ) * W.c₄ = (u : ℚ) ^ 4 * a := by exact_mod_cast ha
  have hbq : (54 : ℚ) * W.c₆ = (u : ℚ) ^ 6 * b := by exact_mod_cast hb
  have w459568 : w923474 (-a) (-b) = w325291 (W.baseChange ℚ) u := by
    ext
    · rfl
    · rfl
    · rfl
    · simp only [w923474, w325291, WeierstrassCurve.baseChange, map_c₄,
        algebraMap_int_eq, eq_intCast]
      push_cast
      rw [eq_div_iff (by positivity)]
      linear_combination haq
    · simp only [w923474, w325291, WeierstrassCurve.baseChange, map_c₆,
        algebraMap_int_eq, eq_intCast]
      push_cast
      rw [eq_div_iff (by positivity)]
      linear_combination hbq
  have hdisc : w160820 (-a) (-b) ≠ 0 := by
    intro h
    apply hΔ
    have hrel := W.c_relation
    have e1 : ((u : ℤ) ^ 4 * a) ^ 3 = (27 * W.c₄) ^ 3 := by rw [ha]
    have e2 : ((u : ℤ) ^ 6 * b) ^ 2 = (54 * W.c₆) ^ 2 := by rw [hb]
    have key : w160820 (-a) (-b) * (u : ℤ) ^ 12 = -78732 * (1728 * W.Δ) := by
      simp only [w160820]
      linear_combination -4 * e1 + 27 * e2 + 78732 * hrel
    rw [h, zero_mul] at key
    linarith
  have w418967 : w102580 (-a) (-b) := by
    intro p hp ⟨w431311, w270758⟩
    have w064718 : ((u * p : ℕ) : ℤ) ^ 4 ∣ 27 * W.c₄ := by
      rw [ha]
      push_cast
      rw [mul_pow]
      exact mul_dvd_mul_left _ (dvd_neg.1 w431311)
    have w954129 : ((u * p : ℕ) : ℤ) ^ 6 ∣ 54 * W.c₆ := by
      rw [hb]
      push_cast
      rw [mul_pow]
      exact mul_dvd_mul_left _ (dvd_neg.1 w270758)
    have w974735 : u * p ≤ u :=
      Nat.le_findGreatest (hbound _ (Nat.mul_pos hu1 hp.pos) w064718 w954129) ⟨w064718, w954129⟩
    have hp1 : p ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using w974735) hu1
    have := hp.two_le
    omega
  have w240261 : c * log (w019674 (W.map (Int.castRingHom ℂ))) ≤ w444119 (-a) (-b) := by
    have hX : w019674 (W.map (Int.castRingHom ℂ)) =
        max (|(W.c₄ : ℝ)| ^ 3) (|(W.c₆ : ℝ)| ^ 2) := by
      simp only [w019674, map_c₄, map_c₆, eq_intCast, Complex.norm_intCast]
    rw [hX, w444119]
    apply hsize
    · by_cases h4 : W.c₄ = 0
      · have w911673 : W.c₆ ≠ 0 := by
          intro w911673
          apply hΔ
          have := W.c_relation
          rw [h4, w911673] at this
          linarith
        have : (1 : ℝ) ≤ |(W.c₆ : ℝ)| := by exact_mod_cast Int.one_le_abs w911673
        exact le_max_of_le_right (one_le_pow₀ this)
      · have : (1 : ℝ) ≤ |(W.c₄ : ℝ)| := by exact_mod_cast Int.one_le_abs h4
        exact le_max_of_le_left (one_le_pow₀ this)
    · have hu' : (u : ℝ) ≤ 36 := by exact_mod_cast w904397
      have w752010 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
      have w870350 : (27 : ℝ) * W.c₄ = (u : ℝ) ^ 4 * a := by exact_mod_cast ha
      have w751357 : (54 : ℝ) * W.c₆ = (u : ℝ) ^ 6 * b := by exact_mod_cast hb
      have w986238 := congrArg abs w870350
      have w779527 := congrArg abs w751357
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 27),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) ^ 4)] at w986238
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 54),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) ^ 6)] at w779527
      have w532452 : |(W.c₄ : ℝ)| ≤ 36 ^ 4 * |(a : ℝ)| := by
        have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ w752010 hu' 4) (abs_nonneg (a : ℝ))
        linarith [abs_nonneg (W.c₄ : ℝ)]
      have w852352 : |(W.c₆ : ℝ)| ≤ 36 ^ 6 * |(b : ℝ)| := by
        have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ w752010 hu' 6) (abs_nonneg (b : ℝ))
        linarith [abs_nonneg (W.c₆ : ℝ)]
      have w437510 : |(W.c₄ : ℝ)| ^ 3 ≤ 36 ^ 12 * |(a : ℝ)| ^ 3 := by
        calc |(W.c₄ : ℝ)| ^ 3 ≤ (36 ^ 4 * |(a : ℝ)|) ^ 3 :=
              pow_le_pow_left₀ (abs_nonneg _) w532452 3
          _ = 36 ^ 12 * |(a : ℝ)| ^ 3 := by ring
      have w851291 : |(W.c₆ : ℝ)| ^ 2 ≤ 36 ^ 12 * (b : ℝ) ^ 2 := by
        calc |(W.c₆ : ℝ)| ^ 2 ≤ (36 ^ 6 * |(b : ℝ)|) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) w852352 2
          _ = 36 ^ 12 * (b : ℝ) ^ 2 := by rw [mul_pow, sq_abs]; ring
      push_cast
      rw [abs_neg, neg_sq]
      refine max_le (w437510.trans ?_) (w851291.trans ?_)
      · gcongr
        exact le_max_left _ _
      · gcongr
        exact le_max_right _ _
  obtain ⟨e, K, hK⟩ := w752395 (W := W.baseChange ℚ) w573381 (w923474 (-a) (-b)) w459568
  refine ⟨-a, -b, e, hdisc, w418967, w240261, fun P => ?_⟩
  unfold w663271
  refine Tendsto.limUnder_eq (w556998 (f := fun m => ((2 ^ m) • P).naiveHeight)
    (g := fun m => ((2 ^ m) • e P).naiveHeight) (K := K) (fun m => ?_)
    (w942388 (-a) (-b) hdisc (e P)))
  rw [← map_nsmul]
  exact hK _

end w387988
