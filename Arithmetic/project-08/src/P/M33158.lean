module
public import P.M83332

namespace w387988

open WeierstrassCurve NumberField
open scoped Classical

variable {L : Type} [Field L]

private lemma w452635 {W : WeierstrassCurve L} {x₁ y₁ x₂ y₂ : L}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) :
    ((36 * x₁ + 3 * W.b₂) - (36 * x₂ + 3 * W.b₂)) ^ 2 *
        ((36 * (Affine.Point.some _ _ h₁ + Affine.Point.some _ _ h₂).xRep 0 + 3 * W.b₂) +
          (36 * (Affine.Point.some _ _ h₁ - Affine.Point.some _ _ h₂).xRep 0 + 3 * W.b₂)) =
      2 * (((36 * x₁ + 3 * W.b₂) + (36 * x₂ + 3 * W.b₂)) *
        ((36 * x₁ + 3 * W.b₂) * (36 * x₂ + 3 * W.b₂) + -27 * W.c₄) + 2 * (-54 * W.c₆)) ∧
    ((36 * x₁ + 3 * W.b₂) - (36 * x₂ + 3 * W.b₂)) ^ 2 *
        ((36 * (Affine.Point.some _ _ h₁ + Affine.Point.some _ _ h₂).xRep 0 + 3 * W.b₂) *
          (36 * (Affine.Point.some _ _ h₁ - Affine.Point.some _ _ h₂).xRep 0 + 3 * W.b₂)) =
      ((36 * x₁ + 3 * W.b₂) * (36 * x₂ + 3 * W.b₂) - -27 * W.c₄) ^ 2 -
        4 * (-54 * W.c₆) * ((36 * x₁ + 3 * W.b₂) + (36 * x₂ + 3 * W.b₂)) := by
  rw [Affine.Point.xRep_add_of_X_ne h₁ h₂ hx, Affine.Point.xRep_sub_of_X_ne h₁ h₂ hx]
  simp only [Matrix.cons_val_zero]
  have e₁ := (Affine.equation_iff _ _).mp h₁.1
  have e₂ := (Affine.equation_iff _ _).mp h₂.1
  have hd : (x₁ - x₂) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hx)
  generalize w291740 : (y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) - (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2
    = w396723
  generalize w194011 : (y₁ + y₂ + W.a₁ * x₂ + W.a₃) ^ 2 + W.a₁ * (y₁ + y₂ + W.a₁ * x₂ + W.a₃) *
    (x₁ - x₂) - (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2 = w536022
  have hu : (x₁ - x₂) ^ 2 * (w396723 / (x₁ - x₂) ^ 2) = w396723 := mul_div_cancel₀ _ hd
  have w573381 : (x₁ - x₂) ^ 2 * (w536022 / (x₁ - x₂) ^ 2) = w536022 := mul_div_cancel₀ _ hd
  generalize w396723 / (x₁ - x₂) ^ 2 = w460362 at hu ⊢
  generalize w536022 / (x₁ - x₂) ^ 2 = w517237 at w573381 ⊢
  subst w291740 w194011
  constructor
  · linear_combination (norm := skip) 46656 * hu + 46656 * w573381 + 93312 * e₁ + 93312 * e₂
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.c₄, WeierstrassCurve.c₆]
    ring1
  · apply mul_left_cancel₀ hd
    linear_combination (norm := skip)
      46656 * (36 * ((x₁ - x₂) ^ 2 * w517237) + 3 * W.b₂ * (x₁ - x₂) ^ 2) * hu +
      46656 * (36 * ((y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) -
        (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) + 3 * W.b₂ * (x₁ - x₂) ^ 2) * w573381 +
      (279936*W.a₁^2*x₁^2 + 1119744*W.a₁^2*x₁*x₂ - 1399680*W.a₁^2*x₂^2 + 1679616*W.a₁*W.a₃*x₁
       - 1679616*W.a₁*W.a₃*x₂ + 1679616*W.a₁*x₁*y₁ - 3359232*W.a₁*x₂*y₂ - 559872*W.a₂*x₁^2
       + 4478976*W.a₂*x₁*x₂ - 2239488*W.a₂*x₂^2 + 1679616*W.a₃*y₁ - 3359232*W.a₃*y₂
       + 1679616*W.a₄*x₁
       + 1679616*W.a₆ - 1679616*x₁^3 + 3359232*x₁^2*x₂ + 3359232*x₁*x₂^2 - 3359232*x₂^3
       + 1679616*y₁^2 - 3359232*y₂^2) * e₁ +
      (-1399680*W.a₁^2*x₁^2 + 1119744*W.a₁^2*x₁*x₂ + 279936*W.a₁^2*x₂^2 - 1679616*W.a₁*W.a₃*x₁
       + 1679616*W.a₁*W.a₃*x₂ + 1679616*W.a₁*x₂*y₂ - 5598720*W.a₂*x₁^2 + 4478976*W.a₂*x₁*x₂
       - 559872*W.a₂*x₂^2 + 1679616*W.a₃*y₂ - 3359232*W.a₄*x₁ + 1679616*W.a₄*x₂ - 1679616*W.a₆
       - 6718464*x₁^3 + 3359232*x₁^2*x₂ + 3359232*x₁*x₂^2 - 1679616*x₂^3 + 1679616*y₂^2) * e₂
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.c₄, WeierstrassCurve.c₆]
    ring1

private lemma w210292 {W : WeierstrassCurve L} {x y : L}
    (h : W.toAffine.Nonsingular x y) (hy : y ≠ W.toAffine.negY x y) :
    4 * ((36 * x + 3 * W.b₂) ^ 3 + -27 * W.c₄ * (36 * x + 3 * W.b₂) + -54 * W.c₆) *
        (36 * (Affine.Point.some _ _ h + Affine.Point.some _ _ h).xRep 0 + 3 * W.b₂) =
      (36 * x + 3 * W.b₂) ^ 4 - 2 * (-27 * W.c₄) * (36 * x + 3 * W.b₂) ^ 2 -
        8 * (-54 * W.c₆) * (36 * x + 3 * W.b₂) + (-27 * W.c₄) ^ 2 := by
  rw [Affine.Point.xRep_add_self_of_Y_ne h hy]
  simp only [Matrix.cons_val_zero]
  have e := (Affine.equation_iff _ _).mp h.1
  have hsq : (y - W.toAffine.negY x y) ^ 2 =
      4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
    simp only [Affine.negY, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    linear_combination 4 * e
  have hD : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 := by
    rw [← hsq]; exact pow_ne_zero _ (sub_ne_zero.mpr hy)
  have hu := mul_div_cancel₀ (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) hD
  generalize (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
    (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) = r at hu ⊢
  linear_combination (norm := skip) 4 * 11664 * 36 * hu
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
    WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring1

private lemma w149347 {W : WeierstrassCurve L} {Q₁ Q₂ : W.toAffine.Point}
    (h₁ : Q₁ ≠ 0) (h₂ : Q₂ ≠ 0) (w713276 : Q₁ ≠ Q₂) (hne' : Q₁ ≠ -Q₂) :
    ((36 * Q₁.xRep 0 + 3 * W.b₂) - (36 * Q₂.xRep 0 + 3 * W.b₂)) ^ 2 *
        ((36 * (Q₁ + Q₂).xRep 0 + 3 * W.b₂) + (36 * (Q₁ - Q₂).xRep 0 + 3 * W.b₂)) =
      2 * (((36 * Q₁.xRep 0 + 3 * W.b₂) + (36 * Q₂.xRep 0 + 3 * W.b₂)) *
        ((36 * Q₁.xRep 0 + 3 * W.b₂) * (36 * Q₂.xRep 0 + 3 * W.b₂) + -27 * W.c₄) +
          2 * (-54 * W.c₆)) ∧
    ((36 * Q₁.xRep 0 + 3 * W.b₂) - (36 * Q₂.xRep 0 + 3 * W.b₂)) ^ 2 *
        ((36 * (Q₁ + Q₂).xRep 0 + 3 * W.b₂) * (36 * (Q₁ - Q₂).xRep 0 + 3 * W.b₂)) =
      ((36 * Q₁.xRep 0 + 3 * W.b₂) * (36 * Q₂.xRep 0 + 3 * W.b₂) - -27 * W.c₄) ^ 2 -
        4 * (-54 * W.c₆) * ((36 * Q₁.xRep 0 + 3 * W.b₂) + (36 * Q₂.xRep 0 + 3 * W.b₂)) := by
  cases Q₁ with
  | zero => exact (h₁ rfl).elim
  | some x₁ y₁ hs₁ =>
    cases Q₂ with
    | zero => exact (h₂ rfl).elim
    | some x₂ y₂ hs₂ =>
      have hx : x₁ ≠ x₂ := by
        intro hx
        rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
          (by simp [hx] : (Affine.Point.some _ _ hs₁).xRep = (Affine.Point.some _ _ hs₂).xRep)
          with h | h
        exacts [w713276 h, hne' h]
      exact w452635 hs₁ hs₂ hx

private lemma w652210 {W : WeierstrassCurve L} {Q : W.toAffine.Point}
    (h : Q ≠ 0) (h₂ : Q + Q ≠ 0) :
    4 * ((36 * Q.xRep 0 + 3 * W.b₂) ^ 3 + -27 * W.c₄ * (36 * Q.xRep 0 + 3 * W.b₂) + -54 * W.c₆) *
        (36 * (Q + Q).xRep 0 + 3 * W.b₂) =
      (36 * Q.xRep 0 + 3 * W.b₂) ^ 4 - 2 * (-27 * W.c₄) * (36 * Q.xRep 0 + 3 * W.b₂) ^ 2 -
        8 * (-54 * W.c₆) * (36 * Q.xRep 0 + 3 * W.b₂) + (-27 * W.c₄) ^ 2 := by
  cases Q with
  | zero => exact (h rfl).elim
  | some x y hs =>
    exact w210292 hs fun hy => h₂ (Affine.Point.add_self_of_Y_eq hy)

section w877358

variable [NumberField L]

private lemma w332655 (v : FinitePlace L) (n : ℕ) : v (n : L) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (FinitePlace.add_le v _ _).trans (max_le ih (by simp))

private lemma w008319 (v : FinitePlace L) {x y : L} {c : ℝ} (hx : v x ≤ c) (hy : v y ≤ c) :
    v (x + y) ≤ c :=
  (FinitePlace.add_le v x y).trans (max_le hx hy)

private lemma w489629 (v : FinitePlace L) {x y : L} {c : ℝ} (hx : v x ≤ c) (hy : v y ≤ c) :
    v (x - y) ≤ c := by
  rw [sub_eq_add_neg]
  exact w008319 v hx (by rwa [map_neg_eq_map])

private lemma w790734 (v : FinitePlace L) (n : ℕ) {x : L} {c : ℝ} (hx : v x ≤ c) :
    v (n * x) ≤ c := by
  rw [map_mul]
  exact (mul_le_of_le_one_left (by positivity) (w332655 v n)).trans hx

private lemma w856211 (v : FinitePlace L) (n : ℕ) [n.AtLeastTwo] {x : L} {c : ℝ}
    (hx : v x ≤ c) : v ((OfNat.ofNat n : L) * x) ≤ c := by
  have h := w790734 v (OfNat.ofNat n) hx
  rwa [Nat.cast_ofNat] at h

private lemma w478998 (v : FinitePlace L) {r : L} (hr : v r < 1) : v (1 + r) = 1 := by
  apply le_antisymm (w008319 v (by simp) hr.le)
  by_contra h
  have h2 := FinitePlace.add_le v (1 + r) (-r)
  rw [add_neg_cancel_right, map_one, map_neg_eq_map] at h2
  exact absurd h2 (not_le.mpr (max_lt (not_le.mp h) hr))

private lemma w831664 (v : FinitePlace L) {x y z : L} {c d e : ℝ} (hx : v x ≤ c)
    (hy : v y ≤ d) (hz : v z ≤ e) : v (x * y * z) ≤ c * d * e := by
  rw [map_mul, map_mul]
  have hd : 0 ≤ d := (by positivity : 0 ≤ v y).trans hy
  have hc : 0 ≤ c := (by positivity : 0 ≤ v x).trans hx
  exact mul_le_mul (mul_le_mul hx hy (by positivity) hc) hz (by positivity) (mul_nonneg hc hd)

private lemma w253132 (v : FinitePlace L) {A B a b u w : L} {S μ : ℝ} (hS : 0 ≤ S)
    (w514332 : S * μ < 1) (hA : v A ≤ S ^ 2) (hB : v B ≤ S ^ 3) (ha : a ≠ 0) (hb : b ≠ 0)
    (hva : v a⁻¹ ≤ μ) (hvb : v b⁻¹ ≤ μ) (hw : w ≠ 0)
    (hsum : (a - b) ^ 2 * (u + w) = 2 * ((a + b) * (a * b + A) + 2 * B))
    (w728137 : (a - b) ^ 2 * (u * w) = (a * b - A) ^ 2 - 4 * B * (a + b)) :
    u ≠ 0 ∧ v (u⁻¹ + w⁻¹ - 2 * a⁻¹ - 2 * b⁻¹) ≤ S ^ 2 * μ ^ 3 := by
  have hμ : 0 ≤ μ := (by positivity : 0 ≤ v a⁻¹).trans hva
  have ht : 0 ≤ S * μ := mul_nonneg hS hμ
  have w038255 : S * μ ≤ 1 := w514332.le
  have h32 : (S * μ) ^ 3 ≤ (S * μ) ^ 2 := pow_le_pow_of_le_one ht w038255 (by norm_num)
  have h42 : (S * μ) ^ 4 ≤ (S * μ) ^ 2 := pow_le_pow_of_le_one ht w038255 (by norm_num)
  have h2 : (S * μ) ^ 2 < 1 := pow_lt_one₀ ht w514332 (by norm_num)
  have hs : v (a⁻¹ + b⁻¹) ≤ μ := w008319 v hva hvb
  have m1 : v (A * a⁻¹ * b⁻¹) ≤ (S * μ) ^ 2 := by
    calc _ ≤ S ^ 2 * μ * μ := w831664 v hA hva hvb
      _ = _ := by ring
  have w066881 : v (B * a⁻¹ * b⁻¹ * (a⁻¹ + b⁻¹)) ≤ (S * μ) ^ 2 := by
    calc _ ≤ S ^ 3 * μ * μ * μ := by
          rw [map_mul]
          exact mul_le_mul (w831664 v hB hva hvb) hs (by positivity)
            (by positivity)
      _ = (S * μ) ^ 3 := by ring
      _ ≤ _ := h32
  have w894543 : v ((A * a⁻¹ * b⁻¹) ^ 2) ≤ (S * μ) ^ 2 := by
    rw [map_pow]
    calc _ ≤ ((S * μ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) m1 2
      _ = (S * μ) ^ 4 := by ring
      _ ≤ _ := h42
  have hden : v ((1 - A * a⁻¹ * b⁻¹) ^ 2 - 4 * B * a⁻¹ * b⁻¹ * (a⁻¹ + b⁻¹)) = 1 := by
    have e : (1 - A * a⁻¹ * b⁻¹) ^ 2 - 4 * B * a⁻¹ * b⁻¹ * (a⁻¹ + b⁻¹) =
        1 + ((A * a⁻¹ * b⁻¹) ^ 2 - 2 * (A * a⁻¹ * b⁻¹) - 4 * (B * a⁻¹ * b⁻¹ * (a⁻¹ + b⁻¹))) := by
      ring
    rw [e]
    apply w478998
    exact lt_of_le_of_lt (w489629 v (w489629 v w894543 (w856211 v 2 m1))
      (w856211 v 4 w066881)) h2
  have e : (1 - A * a⁻¹ * b⁻¹) ^ 2 - 4 * B * a⁻¹ * b⁻¹ * (a⁻¹ + b⁻¹) =
      ((a * b - A) ^ 2 - 4 * B * (a + b)) * (a⁻¹ * b⁻¹) ^ 2 := by
    field_simp
    ring
  have hD : (a * b - A) ^ 2 - 4 * B * (a + b) ≠ 0 := by
    intro hD
    rw [e, hD, zero_mul, map_zero] at hden
    exact zero_ne_one hden
  have hab : (a - b) ^ 2 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at w728137
    exact hD w728137.symm
  have hu : u ≠ 0 := by
    intro h0
    rw [h0, zero_mul, mul_zero] at w728137
    exact hD w728137.symm
  refine ⟨hu, ?_⟩
  have hinv : u⁻¹ + w⁻¹ = 2 * ((a + b) * (a * b + A) + 2 * B) /
      ((a * b - A) ^ 2 - 4 * B * (a + b)) := by
    rw [← hsum, ← w728137, mul_div_mul_left _ _ hab]
    field_simp
    ring
  have he : (u⁻¹ + w⁻¹ - 2 * a⁻¹ - 2 * b⁻¹) *
      ((1 - A * a⁻¹ * b⁻¹) ^ 2 - 4 * B * a⁻¹ * b⁻¹ * (a⁻¹ + b⁻¹)) =
      2 * ((a⁻¹ + b⁻¹) * (3 * (A * a⁻¹ * b⁻¹) - (A * a⁻¹ * b⁻¹) ^ 2 +
        4 * (B * a⁻¹ * b⁻¹ * (a⁻¹ + b⁻¹))) + 2 * (B * (a⁻¹ * b⁻¹) ^ 2)) := by
    rw [e, hinv]
    generalize w675665 : (a * b - A) ^ 2 - 4 * B * (a + b) = D at hD ⊢
    field_simp
    subst w675665
    ring
  have w107972 := congrArg v he
  rw [map_mul, hden, mul_one] at w107972
  rw [w107972]
  apply w856211 v 2
  apply w008319
  · rw [map_mul]
    calc _ ≤ μ * (S * μ) ^ 2 :=
          mul_le_mul hs (w008319 v (w489629 v (w856211 v 3 m1) w894543)
            (w856211 v 4 w066881)) (by positivity) hμ
      _ = _ := by ring
  · apply w856211 v 2
    rw [map_mul, map_pow, map_mul]
    calc _ ≤ S ^ 3 * (μ * μ) ^ 2 := by
          gcongr
      _ = S ^ 2 * μ ^ 3 * (S * μ) := by ring
      _ ≤ S ^ 2 * μ ^ 3 * 1 := by gcongr
      _ = _ := by ring

private lemma w401545 (v : FinitePlace L) {A B a u : L} {S μ : ℝ} (hS : 0 ≤ S)
    (w514332 : S * μ < 1) (hA : v A ≤ S ^ 2) (hB : v B ≤ S ^ 3) (ha : a ≠ 0) (hva : v a⁻¹ ≤ μ)
    (w065700 : 4 * (a ^ 3 + A * a + B) * u = a ^ 4 - 2 * A * a ^ 2 - 8 * B * a + A ^ 2) :
    u ≠ 0 ∧ v (u⁻¹ - 4 * a⁻¹) ≤ S ^ 2 * μ ^ 3 := by
  have hμ : 0 ≤ μ := (by positivity : 0 ≤ v a⁻¹).trans hva
  have ht : 0 ≤ S * μ := mul_nonneg hS hμ
  have w038255 : S * μ ≤ 1 := w514332.le
  have h32 : (S * μ) ^ 3 ≤ (S * μ) ^ 2 := pow_le_pow_of_le_one ht w038255 (by norm_num)
  have h42 : (S * μ) ^ 4 ≤ (S * μ) ^ 2 := pow_le_pow_of_le_one ht w038255 (by norm_num)
  have h2 : (S * μ) ^ 2 < 1 := pow_lt_one₀ ht w514332 (by norm_num)
  have m1 : v (A * a⁻¹ * a⁻¹) ≤ (S * μ) ^ 2 := by
    calc _ ≤ S ^ 2 * μ * μ := w831664 v hA hva hva
      _ = _ := by ring
  have w066881 : v (B * a⁻¹ * a⁻¹ * a⁻¹) ≤ (S * μ) ^ 2 := by
    calc _ ≤ S ^ 3 * μ * μ * μ := by
          rw [map_mul]
          exact mul_le_mul (w831664 v hB hva hva) hva (by positivity) (by positivity)
      _ = (S * μ) ^ 3 := by ring
      _ ≤ _ := h32
  have w894543 : v ((A * a⁻¹ * a⁻¹) ^ 2) ≤ (S * μ) ^ 2 := by
    rw [map_pow]
    calc _ ≤ ((S * μ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) m1 2
      _ = (S * μ) ^ 4 := by ring
      _ ≤ _ := h42
  have hden :
      v (1 - 2 * (A * a⁻¹ * a⁻¹) - 8 * (B * a⁻¹ * a⁻¹ * a⁻¹) + (A * a⁻¹ * a⁻¹) ^ 2) = 1 := by
    have e : 1 - 2 * (A * a⁻¹ * a⁻¹) - 8 * (B * a⁻¹ * a⁻¹ * a⁻¹) + (A * a⁻¹ * a⁻¹) ^ 2 =
        1 + ((A * a⁻¹ * a⁻¹) ^ 2 - 2 * (A * a⁻¹ * a⁻¹) - 8 * (B * a⁻¹ * a⁻¹ * a⁻¹)) := by
      ring
    rw [e]
    apply w478998
    exact lt_of_le_of_lt (w489629 v (w489629 v w894543 (w856211 v 2 m1))
      (w856211 v 8 w066881)) h2
  have e : 1 - 2 * (A * a⁻¹ * a⁻¹) - 8 * (B * a⁻¹ * a⁻¹ * a⁻¹) + (A * a⁻¹ * a⁻¹) ^ 2 =
      (a ^ 4 - 2 * A * a ^ 2 - 8 * B * a + A ^ 2) * a⁻¹ ^ 4 := by
    field_simp
  have hD : a ^ 4 - 2 * A * a ^ 2 - 8 * B * a + A ^ 2 ≠ 0 := by
    intro hD
    rw [e, hD, zero_mul, map_zero] at hden
    exact zero_ne_one hden
  have hu : u ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at w065700
    exact hD w065700.symm
  have hC : 4 * (a ^ 3 + A * a + B) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at w065700
    exact hD w065700.symm
  refine ⟨hu, ?_⟩
  have hinv : u⁻¹ = 4 * (a ^ 3 + A * a + B) / (a ^ 4 - 2 * A * a ^ 2 - 8 * B * a + A ^ 2) := by
    rw [← w065700, div_mul_cancel_left₀ hC]
  have he : (u⁻¹ - 4 * a⁻¹) *
      (1 - 2 * (A * a⁻¹ * a⁻¹) - 8 * (B * a⁻¹ * a⁻¹ * a⁻¹) + (A * a⁻¹ * a⁻¹) ^ 2) =
      4 * (a⁻¹ * (3 * (A * a⁻¹ * a⁻¹) + 9 * (B * a⁻¹ * a⁻¹ * a⁻¹) - (A * a⁻¹ * a⁻¹) ^ 2)) := by
    rw [e, hinv]
    generalize w675665 : a ^ 4 - 2 * A * a ^ 2 - 8 * B * a + A ^ 2 = D at hD ⊢
    field_simp
    subst w675665
    ring
  have w107972 := congrArg v he
  rw [map_mul, hden, mul_one] at w107972
  rw [w107972]
  apply w856211 v 4
  rw [map_mul]
  calc _ ≤ μ * (S * μ) ^ 2 :=
        mul_le_mul hva (w489629 v (w008319 v (w856211 v 3 m1)
          (w856211 v 9 w066881)) w894543) (by positivity) hμ
    _ = _ := by ring

private lemma w315742 (v : FinitePlace L) {x : L} (hx : x ≠ 0) : 0 < v x :=
  FinitePlace.pos_iff.mpr hx

private lemma w185568 (v : FinitePlace L) {A B : L} {S : ℝ} (hS : 0 ≤ S) (hA : v A ≤ S ^ 2)
    (hB : v B ≤ S ^ 3) (N : ℕ) (X : ℕ → L) (hX1 : S < v (X 1))
    (w065700 : 4 * (X 1 ^ 3 + A * X 1 + B) * X 2 = X 1 ^ 4 - 2 * A * X 1 ^ 2 - 8 * B * X 1 + A ^ 2)
    (hsum : ∀ n, 2 ≤ n → n ≤ N → (X n - X 1) ^ 2 * (X (n + 1) + X (n - 1)) =
      2 * ((X n + X 1) * (X n * X 1 + A) + 2 * B))
    (w728137 : ∀ n, 2 ≤ n → n ≤ N → (X n - X 1) ^ 2 * (X (n + 1) * X (n - 1)) =
      (X n * X 1 - A) ^ 2 - 4 * B * (X n + X 1))
    (hN : 1 ≤ N) (w890221 : X (N + 1) = X N) :
    v ((2 * N + 1 : ℕ) : L) * v (X 1) ^ 2 ≤ S ^ 2 := by
  have w498688 : X 1 ≠ 0 := by
    intro h
    rw [h, map_zero] at hX1
    linarith
  have w714569 : 0 < v (X 1)⁻¹ := w315742 v (inv_ne_zero w498688)
  have w992246 : v (X 1) * v (X 1)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ w498688, map_one]
  have w514332 : S * v (X 1)⁻¹ < 1 := by
    calc S * v (X 1)⁻¹ < v (X 1) * v (X 1)⁻¹ := mul_lt_mul_of_pos_right hX1 w714569
      _ = 1 := w992246
  have w740289 : S ^ 2 * v (X 1)⁻¹ ^ 3 ≤ v (X 1)⁻¹ := by
    have h2 : (S * v (X 1)⁻¹) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) w514332.le
    calc S ^ 2 * v (X 1)⁻¹ ^ 3 = v (X 1)⁻¹ * (S * v (X 1)⁻¹) ^ 2 := by ring
      _ ≤ v (X 1)⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 w714569.le
      _ = _ := mul_one _
  have hq : ∀ m : ℕ, v ((X m)⁻¹ - (m : L) ^ 2 * (X 1)⁻¹) ≤ S ^ 2 * v (X 1)⁻¹ ^ 3 →
      v (X m)⁻¹ ≤ v (X 1)⁻¹ := by
    intro m hm
    have e : (X m)⁻¹ = ((X m)⁻¹ - (m : L) ^ 2 * (X 1)⁻¹) + ((m ^ 2 : ℕ) : L) * (X 1)⁻¹ := by
      push_cast
      ring
    rw [e]
    exact w008319 v (hm.trans w740289) (w790734 v _ le_rfl)
  have key : ∀ n, 1 ≤ n → n ≤ N → X n ≠ 0 ∧ X (n + 1) ≠ 0 ∧
      v ((X n)⁻¹ - (n : L) ^ 2 * (X 1)⁻¹) ≤ S ^ 2 * v (X 1)⁻¹ ^ 3 ∧
      v ((X (n + 1))⁻¹ - ((n + 1 : ℕ) : L) ^ 2 * (X 1)⁻¹) ≤ S ^ 2 * v (X 1)⁻¹ ^ 3 := by
    intro n hn1
    induction n, hn1 using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨h2, he⟩ := w401545 v hS w514332 hA hB w498688 le_rfl w065700
      refine ⟨w498688, h2, ?_, ?_⟩
      · simp only [Nat.cast_one, one_pow, one_mul, sub_self, map_zero]
        positivity
      · convert he using 3
        norm_num
    | succ n hn ih =>
      intro hnN
      obtain ⟨w143865, w681292, hd, w110546⟩ := ih (by omega)
      have hs := hsum (n + 1) (by omega) hnN
      have hp := w728137 (n + 1) (by omega) hnN
      rw [Nat.add_sub_cancel] at hs hp
      obtain ⟨hu, he⟩ := w253132 v hS w514332 hA hB w681292 w498688 (hq _ w110546) le_rfl w143865 hs hp
      refine ⟨w681292, hu, w110546, ?_⟩
      have e : (X (n + 1 + 1))⁻¹ - ((n + 1 + 1 : ℕ) : L) ^ 2 * (X 1)⁻¹ =
          (2 * ((X (n + 1))⁻¹ - ((n + 1 : ℕ) : L) ^ 2 * (X 1)⁻¹) -
            ((X n)⁻¹ - (n : L) ^ 2 * (X 1)⁻¹)) +
          ((X (n + 1 + 1))⁻¹ + (X n)⁻¹ - 2 * (X (n + 1))⁻¹ - 2 * (X 1)⁻¹) := by
        push_cast
        ring
      rw [e]
      exact w008319 v (w489629 v (w856211 v 2 w110546) hd) he
  obtain ⟨-, -, w490760, w514725⟩ := key N hN le_rfl
  have e : ((2 * N + 1 : ℕ) : L) * (X 1)⁻¹ =
      ((X N)⁻¹ - (N : L) ^ 2 * (X 1)⁻¹) - ((X (N + 1))⁻¹ - ((N + 1 : ℕ) : L) ^ 2 * (X 1)⁻¹) := by
    rw [w890221]
    push_cast
    ring
  have hb := w489629 v w490760 w514725
  rw [← e, map_mul] at hb
  have hb' : v ((2 * N + 1 : ℕ) : L) ≤ S ^ 2 * v (X 1)⁻¹ ^ 2 := by
    have h3 : v ((2 * N + 1 : ℕ) : L) * v (X 1)⁻¹ ≤ S ^ 2 * v (X 1)⁻¹ ^ 2 * v (X 1)⁻¹ := by
      calc _ ≤ S ^ 2 * v (X 1)⁻¹ ^ 3 := hb
        _ = _ := by ring
    exact le_of_mul_le_mul_right h3 w714569
  calc v ((2 * N + 1 : ℕ) : L) * v (X 1) ^ 2 ≤ S ^ 2 * v (X 1)⁻¹ ^ 2 * v (X 1) ^ 2 :=
        mul_le_mul_of_nonneg_right hb' (by positivity)
    _ = S ^ 2 * (v (X 1) * v (X 1)⁻¹) ^ 2 := by ring
    _ = S ^ 2 := by rw [w992246, one_pow, mul_one]

public theorem w228444 : w729082 := by
  intro L _ _ W p T _ hp w729210 hT k hk v
  obtain ⟨w578897, hkp⟩ := Finset.mem_Ico.mp hk
  have hmul : ∀ m : ℕ, 1 ≤ m → m < p → m • (k • T) ≠ 0 := by
    intro m hm1 hmp h
    rw [smul_smul, ← addOrderOf_dvd_iff_nsmul_eq_zero, hT] at h
    rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
    · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hpP : p • (k • T) = 0 := by
    rw [smul_smul, mul_comm, ← smul_smul, ← hT, addOrderOf_nsmul_eq_zero, smul_zero]
  set P := k • T with hP
  obtain ⟨N, hN⟩ : ∃ N, p = 2 * N + 1 := by
    rcases hp.eq_two_or_odd' with h | h
    · omega
    · obtain ⟨N, hN⟩ := h
      exact ⟨N, hN⟩
  set X : ℕ → L := fun n => 36 * (n • P).xRep 0 + 3 * W.b₂ with hX
  set A : L := -27 * W.c₄ with w948971
  set B : L := -54 * W.c₆ with w332491
  set M := max (v W.c₄ ^ 3) (v W.c₆ ^ 2) with hM
  have w646646 : 0 ≤ M := le_max_of_le_left (by positivity)
  set S := M ^ ((1 : ℝ) / 6) with w677583
  have hS : 0 ≤ S := Real.rpow_nonneg w646646 _
  have w214926 : S ^ 6 = M := by
    rw [w677583, ← Real.rpow_natCast, ← Real.rpow_mul w646646]
    norm_num
  have hc₄ : v W.c₄ ≤ S ^ 2 := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)]
    calc v W.c₄ ^ 3 ≤ M := le_max_left _ _
      _ = (S ^ 2) ^ 3 := by rw [← w214926]; ring
  have w857313 : v W.c₆ ≤ S ^ 3 := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)]
    calc v W.c₆ ^ 2 ≤ M := le_max_right _ _
      _ = (S ^ 3) ^ 2 := by rw [← w214926]; ring
  have hA : v A ≤ S ^ 2 := by
    rw [w948971, neg_mul, map_neg_eq_map]
    exact w856211 v 27 hc₄
  have hB : v B ≤ S ^ 3 := by
    rw [w332491, neg_mul, map_neg_eq_map]
    exact w856211 v 54 w857313
  have hvp : v (p : L) ≤ 1 := w332655 v p
  have hgoal : v (36 * (p : L) ^ 2) * v ((k • T).xRep 0 + W.b₂ / 12) = v (p : L) ^ 2 * v (X 1) := by
    rw [← map_mul, ← map_pow, ← map_mul]
    congr 1
    simp only [hX, one_smul, hP]
    ring
  rw [hgoal]
  have hX1 : 0 ≤ v (X 1) := by positivity
  by_cases w740289 : v (X 1) ≤ S
  · have ht : v (p : L) ^ 2 * v (X 1) ≤ S := by
      calc _ ≤ 1 * S := mul_le_mul (pow_le_one₀ (by positivity) hvp) w740289 hX1 zero_le_one
        _ = S := one_mul S
    calc (v (p : L) ^ 2 * v (X 1)) ^ 6 ≤ S ^ 6 := pow_le_pow_left₀ (by positivity) ht 6
      _ = M := w214926
  · rw [not_le] at w740289
    have hN1 : 1 ≤ N := by omega
    have w065700 : 4 * (X 1 ^ 3 + A * X 1 + B) * X 2 =
        X 1 ^ 4 - 2 * A * X 1 ^ 2 - 8 * B * X 1 + A ^ 2 := by
      have h := w652210 (hmul 1 le_rfl (by omega))
        (by rw [← two_nsmul]; exact hmul 2 (by norm_num) (by omega))
      simp only [hX, w948971, w332491, one_smul, two_nsmul]
      exact h
    have hrel : ∀ n, 2 ≤ n → n ≤ N → (n • P ≠ 0 ∧ P ≠ 0 ∧ n • P ≠ P ∧ n • P ≠ -P) ∧
        n • P + P = (n + 1) • P ∧ n • P - P = (n - 1) • P := by
      intro n hn2 hnN
      have hsub : n • P - P = (n - 1) • P := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [succ_nsmul, add_sub_cancel_right, Nat.add_sub_cancel]
      refine ⟨⟨hmul n (by omega) (by omega), by simpa using hmul 1 le_rfl (by omega), ?_, ?_⟩,
        (succ_nsmul P n).symm, hsub⟩
      · intro h
        have h' : n • P - P = 0 := by rw [h, sub_self]
        rw [hsub] at h'
        exact hmul (n - 1) (by omega) (by omega) h'
      · intro h
        have h' : n • P + P = 0 := by rw [h, neg_add_cancel]
        rw [← succ_nsmul] at h'
        exact hmul (n + 1) (by omega) (by omega) h'
    have hsum : ∀ n, 2 ≤ n → n ≤ N → (X n - X 1) ^ 2 * (X (n + 1) + X (n - 1)) =
        2 * ((X n + X 1) * (X n * X 1 + A) + 2 * B) := by
      intro n hn2 hnN
      obtain ⟨⟨h₁, h₂, w713276, hne'⟩, w081924, hsub⟩ := hrel n hn2 hnN
      have h := (w149347 h₁ h₂ w713276 hne').1
      rw [w081924, hsub] at h
      simp only [hX, w948971, w332491, one_smul]
      exact h
    have w728137 : ∀ n, 2 ≤ n → n ≤ N → (X n - X 1) ^ 2 * (X (n + 1) * X (n - 1)) =
        (X n * X 1 - A) ^ 2 - 4 * B * (X n + X 1) := by
      intro n hn2 hnN
      obtain ⟨⟨h₁, h₂, w713276, hne'⟩, w081924, hsub⟩ := hrel n hn2 hnN
      have h := (w149347 h₁ h₂ w713276 hne').2
      rw [w081924, hsub] at h
      simp only [hX, w948971, w332491, one_smul]
      exact h
    have w890221 : X (N + 1) = X N := by
      have h : (N + 1) • P = -(N • P) := by
        apply eq_neg_of_add_eq_zero_left
        rw [← add_nsmul, show N + 1 + N = p by omega, hpP]
      simp only [hX, h, Affine.Point.xRep_neg]
    have hc := w185568 v hS hA hB N X w740289 w065700 hsum w728137 hN1 w890221
    rw [← hN] at hc
    have ht : (v (p : L) ^ 2 * v (X 1)) ^ 2 ≤ S ^ 2 := by
      calc (v (p : L) ^ 2 * v (X 1)) ^ 2 = v (p : L) ^ 3 * (v (p : L) * v (X 1) ^ 2) := by ring
        _ ≤ 1 * S ^ 2 := mul_le_mul (pow_le_one₀ (by positivity) hvp) hc (by positivity)
            zero_le_one
        _ = S ^ 2 := one_mul _
    calc (v (p : L) ^ 2 * v (X 1)) ^ 6 = ((v (p : L) ^ 2 * v (X 1)) ^ 2) ^ 3 := by ring
      _ ≤ (S ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) ht 3
      _ = M := by rw [← w214926]; ring

end w877358

end w387988
