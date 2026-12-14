module

public import P.M56960
public import P.M66338

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField WeierstrassCurve

section w314029

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (D : Γ)

private def w018730 (k : ℕ) (a : K) : Γ := v a ^ 12 / D ^ k

private lemma w811669 (k l : ℕ) (a b : K) :
    w018730 v D (k + l) (a * b) = w018730 v D k a * w018730 v D l b := by
  simp only [w018730, map_mul, mul_pow, pow_add, mul_div_mul_comm]

private lemma w997755 (k : ℕ) {u : K} (hu : v u = 1) (a : K) :
    w018730 v D k (u * a) = w018730 v D k a := by
  simp only [w018730, map_mul, hu, one_mul]

private lemma w826134 (k : ℕ) (a : K) : w018730 v D k (-a) = w018730 v D k a := by
  simp only [w018730, Valuation.map_neg]

private lemma w224949 (k : ℕ) {a b : K} (h : v a ≤ v b) :
    w018730 v D k a ≤ w018730 v D k b := by
  simp only [w018730, div_eq_mul_inv]
  exact mul_le_mul_left (pow_le_pow_left' h 12) _

private lemma w802452 (k : ℕ) (a b : K) :
    w018730 v D k (a + b) ≤ max (w018730 v D k a) (w018730 v D k b) := by
  rcases le_max_iff.1 (v.map_add a b) with h | h
  · exact le_max_of_le_left (w224949 v D k h)
  · exact le_max_of_le_right (w224949 v D k h)

private lemma w916810 (k : ℕ) {a b : K} (h : w018730 v D k b < w018730 v D k a) :
    w018730 v D k (a + b) = w018730 v D k a := by
  have w573381 : v b < v a := not_le.mp fun hc => absurd (w224949 v D k hc) (not_le.mpr h)
  rw [w018730, v.map_add_eq_of_lt_left w573381, w018730]

private lemma w381053 {k : ℕ} {a b : K} (ha : w018730 v D k a ≤ 1)
    (hb : w018730 v D k b ≤ 1) : w018730 v D k (a + b) ≤ 1 :=
  (w802452 v D k a b).trans (max_le ha hb)

private lemma w476088 {k : ℕ} {a b : K} (ha : w018730 v D k a < 1)
    (hb : w018730 v D k b < 1) : w018730 v D k (a + b) < 1 :=
  (w802452 v D k a b).trans_lt (max_lt ha hb)

private lemma w457003 {k : ℕ} {a b : K} (ha : w018730 v D k a ≤ 1)
    (hb : w018730 v D k b ≤ 1) : w018730 v D k (a - b) ≤ 1 := by
  rw [sub_eq_add_neg]
  exact w381053 v D ha (by rwa [w826134])

private lemma w086080 {k : ℕ} {a b : K} (ha : w018730 v D k a < 1)
    (hb : w018730 v D k b < 1) : w018730 v D k (a - b) < 1 := by
  rw [sub_eq_add_neg]
  exact w476088 v D ha (by rwa [w826134])

private lemma w789626 {k l : ℕ} {a b : K} (ha : w018730 v D k a ≤ 1)
    (hb : w018730 v D l b ≤ 1) : w018730 v D (k + l) (a * b) ≤ 1 := by
  rw [w811669]
  exact mul_le_one' ha hb

private lemma w358503 {k l : ℕ} {a b : K} (ha : w018730 v D k a < 1)
    (hb : w018730 v D l b ≤ 1) : w018730 v D (k + l) (a * b) < 1 := by
  rw [w811669]
  exact (mul_le_of_le_one_right' hb).trans_lt ha

private lemma w711861 {k l : ℕ} {a b c : K} (hc : c = a * b)
    (hc1 : ¬w018730 v D (k + l) c < 1) (ha : w018730 v D k a < 1) :
    1 < w018730 v D l b := by
  by_contra hb
  rw [hc] at hc1
  exact hc1 (w358503 v D ha (not_lt.mp hb))

private lemma w047146 {n e m k : ℕ} (hn : n * e = 12) (hk : m * e = k)
    (hD : D ≠ 0) {a : K} (h : v (a ^ n) ≤ D ^ m) : w018730 v D k a ≤ 1 := by
  rw [w018730, div_le_one₀ (pow_pos (zero_lt_iff.2 hD) _), ← hn, ← hk, pow_mul, pow_mul,
    ← map_pow]
  exact pow_le_pow_left' h e

private lemma w161712 {n e m k : ℕ} (hn : n * e = 12) (hk : m * e = k)
    (he : e ≠ 0) (hD : D ≠ 0) {a : K} (h : v (a ^ n) < D ^ m) : w018730 v D k a < 1 := by
  rw [w018730, div_lt_one₀ (pow_pos (zero_lt_iff.2 hD) _), ← hn, ← hk, pow_mul, pow_mul,
    ← map_pow]
  exact pow_lt_pow_left₀ h zero_le he

private lemma w731333 (hD : D ≠ 0) {a : K} (h : 1 < w018730 v D 2 a) :
    D < v (a ^ 6) := by
  by_contra hc
  have hle : v a ^ 12 ≤ D ^ 2 := by
    calc v a ^ 12 = v (a ^ 6) ^ 2 := by rw [map_pow, ← pow_mul]
      _ ≤ D ^ 2 := pow_le_pow_left' (not_lt.mp hc) 2
  exact (not_le.mpr h) ((div_le_one₀ (pow_pos (zero_lt_iff.2 hD) _)).2 hle)

private lemma w885397 (hD : D ≠ 0) {a : K} (ha : v a = D) :
    w018730 v D 12 a = 1 := by
  rw [w018730, ha]
  exact div_self (pow_ne_zero _ hD)

private lemma w732905 {a b : Γ} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) :
    a = 1 := by
  refine le_antisymm ha (not_lt.mp fun hlt => ?_)
  have := (mul_le_of_le_one_right' hb (a := a)).trans_lt hlt
  rw [h] at this
  exact lt_irrefl _ this

private lemma w262631 (w291978 : v 2 = 1) (w677075 : v 3 = 1) (a b : ℕ) :
    v ((2 : K) ^ a * 3 ^ b) = 1 := by
  simp only [map_mul, map_pow, w291978, w677075, one_pow, one_mul]

end w314029

section w569116

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

private lemma w373336 {W : WeierstrassCurve K} {x y : K} (h : W.toAffine.Equation x y) :
    432 * (2 * y + W.a₁ * x + W.a₃) ^ 2 =
      (12 * x + W.b₂) ^ 3 - 3 * W.c₄ * (12 * x + W.b₂) - 2 * W.c₆ := by
  rw [Affine.equation_iff] at h
  simp only [b₂, b₄, b₆, c₄, c₆]
  linear_combination 1728 * h

private lemma w461532 (W : WeierstrassCurve K) (w291978 : v 2 = 1)
    (w677075 : v 3 = 1) (hD : v W.Δ ≠ 0) (hc₄ : w018730 v (v W.Δ) 4 W.c₄ ≤ 1)
    (w857313 : w018730 v (v W.Δ) 6 W.c₆ ≤ 1) {X Y : K}
    (hXY : 432 * Y ^ 2 = X ^ 3 - 3 * W.c₄ * X - 2 * W.c₆) (hX : w018730 v (v W.Δ) 2 X ≤ 1)
    (hY : w018730 v (v W.Δ) 3 Y < 1) : ¬w018730 v (v W.Δ) 4 (X * X - W.c₄) < 1 := by
  intro hg
  have w759487 : 3456 * W.Δ = (X * X - W.c₄) * (W.c₄ * (X * X) - W.c₆ * X - 2 * (W.c₄ * W.c₄)) -
      432 * (Y * Y * (W.c₄ * X - W.c₆)) := by
    linear_combination 2 * W.c_relation + (W.c₄ * X - W.c₆) * hXY
  have h2 : v (2 : K) = 1 := w291978
  have w178798 : v (432 : K) = 1 := by
    have := w262631 v w291978 w677075 4 3
    norm_num at this
    exact this
  have w457592 : v (3456 : K) = 1 := by
    have := w262631 v w291978 w677075 7 3
    norm_num at this
    exact this
  have hh : w018730 v (v W.Δ) 8
      (W.c₄ * (X * X) - W.c₆ * X - 2 * (W.c₄ * W.c₄)) ≤ 1 := by
    refine w457003 v _ (w457003 v _ ?_ ?_) ?_
    · exact w789626 v _ (k := 4) (l := 4) hc₄ (w789626 v _ hX hX)
    · exact w789626 v _ (k := 6) (l := 2) w857313 hX
    · rw [w997755 v _ 8 h2]
      exact w789626 v _ (k := 4) (l := 4) hc₄ hc₄
  have hA : w018730 v (v W.Δ) 12 ((X * X - W.c₄) *
      (W.c₄ * (X * X) - W.c₆ * X - 2 * (W.c₄ * W.c₄))) < 1 :=
    w358503 v _ (k := 4) (l := 8) hg hh
  have hB : w018730 v (v W.Δ) 12 (432 * (Y * Y * (W.c₄ * X - W.c₆))) < 1 := by
    rw [w997755 v _ 12 w178798]
    refine w358503 v _ (k := 6) (l := 6)
      (w358503 v _ (k := 3) (l := 3) hY hY.le) ?_
    exact w457003 v _ (w789626 v _ (k := 4) (l := 2) hc₄ hX) w857313
  have hC := w086080 v _ hA hB
  rw [← w759487, w997755 v _ 12 w457592, w885397 v _ hD rfl] at hC
  exact lt_irrefl _ hC

end w569116

section Slope

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

private lemma w351935 (W : WeierstrassCurve K) (w291978 : v 2 = 1) (w677075 : v 3 = 1)
    (hD : v W.Δ ≠ 0) (hc₄ : w018730 v (v W.Δ) 4 W.c₄ ≤ 1)
    (w857313 : w018730 v (v W.Δ) 6 W.c₆ ≤ 1) {X Y Λ : K}
    (hXY : 432 * Y ^ 2 = X ^ 3 - 3 * W.c₄ * X - 2 * W.c₆) (hX : w018730 v (v W.Δ) 2 X ≤ 1)
    (hY : w018730 v (v W.Δ) 3 Y < 1) (hΛ : X * X - W.c₄ = 24 * Y * Λ) :
    1 < w018730 v (v W.Δ) 1 Λ := by
  have w777271 : v (24 : K) = 1 := by
    have := w262631 v w291978 w677075 3 1
    norm_num at this
    exact this
  exact w711861 v _ (k := 3) (l := 1) hΛ
    (w461532 v W w291978 w677075 hD hc₄ w857313 hXY hX hY)
    (by rw [w997755 v _ 3 w777271]; exact hY)

private lemma w456708 (W : WeierstrassCurve K) (w291978 : v 2 = 1) (w677075 : v 3 = 1)
    (hD : v W.Δ ≠ 0) (hc₄ : w018730 v (v W.Δ) 4 W.c₄ ≤ 1)
    (w857313 : w018730 v (v W.Δ) 6 W.c₆ ≤ 1) {X₁ Y₁ X₂ Y₂ Λ : K}
    (w217373 : 432 * Y₁ ^ 2 = X₁ ^ 3 - 3 * W.c₄ * X₁ - 2 * W.c₆)
    (w202983 : 432 * Y₂ ^ 2 = X₂ ^ 3 - 3 * W.c₄ * X₂ - 2 * W.c₆)
    (hX₁ : w018730 v (v W.Δ) 2 X₁ ≤ 1) (hX₂ : w018730 v (v W.Δ) 2 X₂ ≤ 1)
    (hX : w018730 v (v W.Δ) 2 (X₁ - X₂) < 1) (hY : w018730 v (v W.Δ) 3 (Y₁ - Y₂) < 1)
    (w713276 : X₁ ≠ X₂) (hΛ : 12 * (Y₁ + Y₂) = (X₁ - X₂) * Λ) :
    1 < w018730 v (v W.Δ) 1 Λ := by
  have h12 : v (12 : K) = 1 := by
    have := w262631 v w291978 w677075 2 1
    norm_num at this
    exact this
  have w859713 : v (36 : K) = 1 := by
    have := w262631 v w291978 w677075 2 2
    norm_num at this
    exact this
  by_cases w019538 : w018730 v (v W.Δ) 3 Y₁ < 1
  · have hN : X₁ * X₁ + X₁ * X₂ + X₂ * X₂ - 3 * W.c₄ = 36 * (Y₁ - Y₂) * Λ := by
      refine mul_left_cancel₀ (sub_ne_zero.2 w713276) ?_
      linear_combination w202983 - w217373 + 36 * (Y₁ - Y₂) * hΛ
    have hsplit : X₁ * X₁ + X₁ * X₂ + X₂ * X₂ - 3 * W.c₄ =
        3 * (X₁ * X₁ - W.c₄) + (X₂ - X₁) * (X₂ + 2 * X₁) := by ring
    have hA : ¬w018730 v (v W.Δ) 4 (3 * (X₁ * X₁ - W.c₄)) < 1 := by
      rw [w997755 v _ 4 w677075]
      exact w461532 v W w291978 w677075 hD hc₄ w857313 w217373 hX₁ w019538
    have hB : w018730 v (v W.Δ) 4 ((X₂ - X₁) * (X₂ + 2 * X₁)) < 1 := by
      refine w358503 v _ (k := 2) (l := 2) ?_ ?_
      · rw [← neg_sub, w826134]
        exact hX
      · exact w381053 v _ hX₂ (by rw [w997755 v _ 2 w291978]; exact hX₁)
    have w333697 : ¬w018730 v (v W.Δ) 4 (X₁ * X₁ + X₁ * X₂ + X₂ * X₂ - 3 * W.c₄) < 1 := by
      rw [hsplit, w916810 v _ 4 (hB.trans_le (not_lt.mp hA))]
      exact hA
    exact w711861 v _ (k := 3) (l := 1) hN w333697
      (by rw [w997755 v _ 3 w859713]; exact hY)
  · have hsum : Y₁ + Y₂ = 2 * Y₁ + -(Y₁ - Y₂) := by ring
    have w619423 : ¬w018730 v (v W.Δ) 3 (12 * (Y₁ + Y₂)) < 1 := by
      rw [w997755 v _ 3 h12, hsum, w916810           v _ 3, w997755 v _ 3 w291978]
      · exact w019538
      · rw [w826134, w997755 v _ 3 w291978]
        exact hY.trans_le (not_lt.mp w019538)
    exact w711861 v _ (k := 2) (l :=                 1) hΛ w619423 hX

end Slope

section w078805

variable {K Γ : Type*} [Field K] [DecidableEq K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ)

private lemma w326264 (W : WeierstrassCurve K) (w291978 : v 2 = 1) (w677075 : v 3 = 1)
    (hD : v W.Δ ≠ 0) (hc₄ : w018730 v (v W.Δ) 4 W.c₄ ≤ 1)
    (w857313 : w018730 v (v W.Δ) 6 W.c₆ ≤ 1) {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hX₁ : w018730 v (v W.Δ) 2 (12 * x₁ + W.b₂) ≤ 1)
    (hX₂ : w018730 v (v W.Δ) 2 (12 * x₂ + W.b₂) ≤ 1)
    (hX : w018730 v (v W.Δ) 2 (12 * (x₁ - x₂)) < 1)
    (hY : w018730 v (v W.Δ) 3 (2 * (y₁ - y₂) + W.a₁ * (x₁ - x₂)) < 1)
    (w713276 : ¬(x₁ = x₂ ∧ y₁ = y₂)) :
    1 < w018730 v (v W.Δ) 2
      (12 * W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)) +
        W.b₂) := by
  have h12 : v (12 : K) = 1 := by
    have := w262631 v w291978 w677075 2 1
    norm_num at this
    exact this
  suffices hΛ : 1 < w018730 v (v W.Δ) 1
      (2 * W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂) + W.a₁) by
    set ℓ := W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)
    have hsum : 12 * W.toAffine.addX x₁ x₂ ℓ + W.b₂ =
        3 * ((2 * ℓ + W.a₁) * (2 * ℓ + W.a₁)) + -((12 * x₁ + W.b₂) + (12 * x₂ + W.b₂)) := by
      simp only [Affine.addX, b₂]
      ring
    have hsq := w811669 v (v W.Δ) 1 1 (2 * ℓ + W.a₁) (2 * ℓ + W.a₁)
    norm_num only at hsq
    have w619423 : 1 < w018730 v (v W.Δ) 2 (3 * ((2 * ℓ + W.a₁) * (2 * ℓ + W.a₁))) := by
      rw [w997755 v _ 2 w677075, hsq]
      exact hΛ.trans_le (le_mul_of_one_le_right' hΛ.le)
    rw [hsum, w916810 v _ 2]
    · exact w619423
    · rw [w826134]
      exact (w381053 v _ hX₁ hX₂).trans_lt w619423
  have hS₁ := w373336 h₁
  have hS₂ := w373336 h₂
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ y₂ := fun hy => w713276 ⟨hx, hy⟩
    have hy' : y₁ = W.toAffine.negY x₂ y₂ := (Affine.Y_eq_of_X_eq h₁ h₂ hx).resolve_left hy
    have w019538 : 2 * y₁ + W.a₁ * x₁ + W.a₃ ≠ 0 := by
      intro h0
      apply hy
      simp only [Affine.negY] at hy'
      linear_combination h0 - hy' - W.a₁ * hx
    have hden : y₁ - W.toAffine.negY x₁ y₁ ≠ 0 := by
      simp only [Affine.negY]
      intro h0
      exact w019538 (by linear_combination h0)
    have hℓ : W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂) * (y₁ - W.toAffine.negY x₁ y₁) =
        3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ := by
      rw [Affine.slope_of_Y_ne hx (by rwa [Affine.negY_negY])]
      exact div_mul_cancel₀ _ hden
    generalize W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂) = ℓ at hℓ ⊢
    simp only [Affine.negY] at hℓ hy'
    refine w351935 v W w291978 w677075 hD hc₄ w857313 hS₁ hX₁ ?_ ?_
    · have w594193 : 2 * (y₁ - y₂) + W.a₁ * (x₁ - x₂) = 2 * (2 * y₁ + W.a₁ * x₁ + W.a₃) := by
        linear_combination (-2) * hy' - W.a₁ * hx
      rw [w594193, w997755 v _ 3 w291978] at hY
      exact hY
    · simp only [b₂, b₄, c₄]
      linear_combination (-48) * hℓ
  · have hℓ : W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂) * (x₁ - x₂) =
        y₁ - W.toAffine.negY x₂ y₂ := by
      rw [Affine.slope_of_X_ne hx]
      exact div_mul_cancel₀ _ (sub_ne_zero.2 hx)
    generalize W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂) = ℓ at hℓ ⊢
    simp only [Affine.negY] at hℓ
    have hne' : 12 * x₁ + W.b₂ ≠ 12 * x₂ + W.b₂ := by
      intro h0
      have w683721 : (12 : K) ≠ 0 := fun h => by simp [h] at h12
      exact hx (mul_left_cancel₀ w683721 (by linear_combination h0))
    have w660390 : 12 * x₁ + W.b₂ - (12 * x₂ + W.b₂) = 12 * (x₁ - x₂) := by ring
    have w948063 : 2 * y₁ + W.a₁ * x₁ + W.a₃ - (2 * y₂ + W.a₁ * x₂ + W.a₃) =
        2 * (y₁ - y₂) + W.a₁ * (x₁ - x₂) := by ring
    refine w456708 v W w291978 w677075 hD hc₄ w857313 hS₁ hS₂ hX₁ hX₂ (by rwa [w660390])
      (by rwa [w948063]) hne' ?_
    linear_combination (-24) * hℓ

end w078805

private theorem w690806 (hI : w358920) :
    w553833 := by
  intro L _ _ W w p x₁ y₁ x₂ y₂ h₁ h₂ hΔ hp w258551 hc₄ hP₁ hP₂ hX hY
  classical
  by_contra w713276
  have hD : w.valuation L W.Δ ≠ 0 := (Valuation.ne_zero_iff _).2 hΔ
  have w542076 : w.valuation L (6 : L) ≤ 1 := by exact_mod_cast w.valuation_le_one (6 : 𝓞 L)
  have w876976 : w.valuation L (p : L) ≤ 1 := by exact_mod_cast w.valuation_le_one (p : 𝓞 L)
  have w558977 : w.valuation L (2 : L) ≤ 1 := by exact_mod_cast w.valuation_le_one (2 : 𝓞 L)
  have w771970 : w.valuation L (3 : L) ≤ 1 := by exact_mod_cast w.valuation_le_one (3 : 𝓞 L)
  have w911673 : w.valuation L (6 : L) = 1 :=
    w732905 w542076 w876976 (by rw [← map_mul]; exact w258551)
  have h23 : w.valuation L (2 : L) * w.valuation L (3 : L) = 1 := by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num, w911673]
  have w291978 : w.valuation L (2 : L) = 1 := w732905 w558977 w771970 h23
  have w677075 : w.valuation L (3 : L) = 1 :=
    w732905 w771970 w558977 (by rw [mul_comm]; exact h23)
  have h1728 : w.valuation L (1728 : L) = 1 := by
    have := w262631 (w.valuation L) w291978 w677075 6 3
    norm_num at this
    exact this
  have w060483 : w018730 (w.valuation L) (w.valuation L W.Δ) 4 W.c₄ ≤ 1 :=
    w047146 _ _ (n := 3) (e := 4) (m := 1) rfl rfl hD (by rwa [pow_one])
  have w518427 : w018730 (w.valuation L) (w.valuation L W.Δ) 6 W.c₆ ≤ 1 := by
    refine w047146 _ _ (n := 2) (e := 6) (m := 1) rfl rfl hD ?_
    rw [pow_one, show W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ by linear_combination W.c_relation]
    refine (Valuation.map_sub _ _ _).trans (max_le hc₄ ?_)
    rw [map_mul, h1728, one_mul]
  obtain ⟨hX₁, -⟩ := hI L W w p x₁ y₁ h₁ hΔ hp w258551 hc₄ hP₁
  obtain ⟨hX₂, -⟩ := hI L W w p x₂ y₂ h₂ hΔ hp w258551 hc₄ hP₂
  have hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ (W.toAffine.negY x₂ y₂)) := by
    rwa [Affine.negY_negY]
  have hQ : p • (Affine.Point.some x₁ y₁ h₁ + -Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) =
      0 := by
    rw [smul_add, smul_neg, hP₁, hP₂, neg_zero, add_zero]
  rw [Affine.Point.neg_some, Affine.Point.add_some hxy] at hQ
  obtain ⟨hX₃, -⟩ := hI L W w p _ _ _ hΔ hp w258551 hc₄ hQ
  refine (not_lt.mpr hX₃) (w731333 _ _ hD ?_)
  exact w326264 (w.valuation L) W w291978 w677075 hD w060483 w518427 h₁.1 h₂.1
    (w047146 _ _ (n := 6) (e := 2) (m := 1) rfl rfl hD (by rwa [pow_one]))
    (w047146 _ _ (n := 6) (e := 2) (m := 1) rfl rfl hD (by rwa [pow_one]))
    (w161712 _ _ (n := 6) (e := 2) (m := 1) rfl rfl two_ne_zero hD
      (by rwa [pow_one]))
    (w161712 _ _ (n := 4) (e := 3) (m := 1) rfl rfl three_ne_zero hD
      (by rwa [pow_one])) w713276

theorem w046126 : w553833 :=
  w690806 w788038

end w387988
