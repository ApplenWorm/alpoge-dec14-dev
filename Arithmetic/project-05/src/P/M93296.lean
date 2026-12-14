module
public import P.M17592

public section

noncomputable section

namespace w387988

open WeierstrassCurve
open scoped WithZero

variable {K : Type} [Field K] {v : Valuation K ℤᵐ⁰} {A B : K}

private lemma w344954 {a b c w : ℤᵐ⁰} (ha : a ≤ w) (hb : b ≤ w) (hc : c < 1) (hw : 0 < w) :
    a * b * c < w ^ 2 :=
  calc a * b * c ≤ w * w * c := mul_le_mul_of_nonneg_right (mul_le_mul' ha hb) zero_le
    _ < w * w * 1 := mul_lt_mul_of_pos_left hc (mul_pos hw hw)
    _ = w ^ 2 := by rw [mul_one, sq]

private lemma w103708 {x y : K} (h : y ^ 2 = x ^ 3 + A * x + B) :
    -(4 * A ^ 3 + 27 * B ^ 2) = (3 * x) ^ 2 * ((3 * x ^ 2 + A) ^ 2 - 4 * (3 * x) * y ^ 2) +
      (18 * (3 * x) * (3 * x ^ 2 + A) * y ^ 2 - 4 * (3 * x ^ 2 + A) ^ 3 - 27 * y ^ 4) := by
  have hB : B = y ^ 2 - x ^ 3 - A * x := by linear_combination -h
  subst hB
  ring

private def w523578 (v : Valuation K ℤᵐ⁰) (A B x y : K) : Prop :=
  y ^ 2 = x ^ 3 + A * x + B ∧ v x ≤ 1 ∧ v y < 1 ∧ v (3 * x ^ 2 + A) < 1

private def depth (v : Valuation K ℤᵐ⁰) (A x y : K) : ℤᵐ⁰ := max (v (3 * x ^ 2 + A)) (v y)

private lemma w635479 (h2 : v 2 = 1) (h3 : v 3 = 1) : v 4 = 1 ∧ v 18 = 1 ∧ v 27 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
  · rw [show (18 : K) = 2 * 3 * 3 by norm_num, map_mul, map_mul, h2, h3, one_mul, one_mul]
  · rw [show (27 : K) = 3 * 3 * 3 by norm_num, map_mul, map_mul, h3, one_mul, one_mul]

private lemma w391650 (h3 : v 3 = 1) (hA : v A = 1) {x y : K} (hs : w523578 v A B x y) :
    v x = 1 := by
  obtain ⟨-, hx, -, hb⟩ := hs
  refine le_antisymm hx (not_lt.1 fun hlt => ?_)
  have h1 : v (3 * x ^ 2) < v A := by
    rw [map_mul, map_pow, h3, one_mul, hA]
    exact pow_lt_one₀ zero_le hlt two_ne_zero
  rw [Valuation.map_add_eq_of_lt_right v h1, hA] at hb
  exact lt_irrefl _ hb

private lemma w171440 (h3 : v 3 = 1) {x y : K} (hs : w523578 v A B x y) :
    v (2 * A * x + 3 * B) < 1 := by
  obtain ⟨he, hx, hy, hb⟩ := hs
  have e : 2 * A * x + 3 * B = 3 * y ^ 2 - x * (3 * x ^ 2 + A) := by linear_combination -3 * he
  rw [e]
  refine Valuation.map_sub_lt v ?_ ?_
  · rw [map_mul, map_pow, h3, one_mul]
    exact pow_lt_one₀ zero_le hy two_ne_zero
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hx).trans_lt hb

private lemma w140632 (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1) {x₁ y₁ x₂ y₂ : K}
    (hs₁ : w523578 v A B x₁ y₁) (hs₂ : w523578 v A B x₂ y₂) : v (x₁ - x₂) < 1 := by
  have e : 2 * A * (x₁ - x₂) = (2 * A * x₁ + 3 * B) - (2 * A * x₂ + 3 * B) := by ring
  have h := Valuation.map_sub_lt v (w171440 h3 hs₁) (w171440 h3 hs₂)
  rwa [← e, map_mul, map_mul, h2, hA, one_mul, one_mul] at h

private lemma w488862 (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1)
    (hD : v (4 * A ^ 3 + 27 * B ^ 2) ≠ 0) {x y : K} (hs : w523578 v A B x y) :
    0 < depth v A x y ∧ depth v A x y < 1 ∧ v (4 * A ^ 3 + 27 * B ^ 2) ≤ depth v A x y ^ 2 ∧
      (v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x y ^ 2 ↔
        v ((3 * x ^ 2 + A) ^ 2 - 4 * (3 * x) * y ^ 2) < depth v A x y ^ 2) := by
  have hx1 := w391650 h3 hA hs
  obtain ⟨he, -, hy, hb⟩ := hs
  set w := depth v A x y with hw
  have hbw : v (3 * x ^ 2 + A) ≤ w := le_max_left _ _
  have hyw : v y ≤ w := le_max_right _ _
  have hw1 : w < 1 := max_lt hb hy
  obtain ⟨h4, w643135, w353514⟩ := w635479 (v := v) h2 h3
  have hQ : v ((3 * x) ^ 2 * ((3 * x ^ 2 + A) ^ 2 - 4 * (3 * x) * y ^ 2)) =
      v ((3 * x ^ 2 + A) ^ 2 - 4 * (3 * x) * y ^ 2) := by
    rw [map_mul, map_pow, map_mul, h3, hx1, one_mul, one_pow, one_mul]
  have w662433 : v ((3 * x ^ 2 + A) ^ 2 - 4 * (3 * x) * y ^ 2) ≤ w ^ 2 := by
    refine Valuation.map_sub_le v ?_ ?_
    · rw [map_pow]; exact pow_le_pow_left₀ zero_le hbw 2
    · rw [map_mul, map_mul, map_mul, map_pow, h4, h3, hx1, one_mul, one_mul, one_mul]
      exact pow_le_pow_left₀ zero_le hyw 2
  have hR : ∀ g : ℤᵐ⁰, w ^ 3 ≤ g →
      v (18 * (3 * x) * (3 * x ^ 2 + A) * y ^ 2 - 4 * (3 * x ^ 2 + A) ^ 3 - 27 * y ^ 4) ≤ g := by
    intro g w731638
    refine Valuation.map_sub_le v (Valuation.map_sub_le v ?_ ?_) ?_
    · rw [map_mul, map_mul, map_mul, map_mul, map_pow, w643135, h3, hx1, one_mul, one_mul, one_mul]
      refine le_trans ?_ w731638
      rw [pow_succ' w 2]
      exact mul_le_mul' hbw (pow_le_pow_left₀ zero_le hyw 2)
    · rw [map_mul, map_pow, h4, one_mul]
      exact (pow_le_pow_left₀ zero_le hbw 3).trans w731638
    · rw [map_mul, map_pow, w353514, one_mul]
      exact (pow_le_pow_left₀ zero_le hyw 4).trans
        ((pow_le_pow_of_le_one zero_le hw1.le (by norm_num)).trans w731638)
  have w739702 : v (4 * A ^ 3 + 27 * B ^ 2) =
      v ((3 * x) ^ 2 * ((3 * x ^ 2 + A) ^ 2 - 4 * (3 * x) * y ^ 2) +
        (18 * (3 * x) * (3 * x ^ 2 + A) * y ^ 2 - 4 * (3 * x ^ 2 + A) ^ 3 - 27 * y ^ 4)) := by
    rw [← w103708 he, Valuation.map_neg]
  have w188873 : v (4 * A ^ 3 + 27 * B ^ 2) ≤ w ^ 2 := by
    rw [w739702]
    exact Valuation.map_add_le v (hQ ▸ w662433)
      (hR _ (pow_le_pow_of_le_one zero_le hw1.le (by norm_num)))
  have hw0 : 0 < w := by
    refine lt_of_le_of_ne zero_le fun h0 => hD (le_antisymm ?_ zero_le)
    rwa [← h0, zero_pow two_ne_zero] at w188873
  have w763129 : v (18 * (3 * x) * (3 * x ^ 2 + A) * y ^ 2 - 4 * (3 * x ^ 2 + A) ^ 3 - 27 * y ^ 4)
      < w ^ 2 := (hR _ le_rfl).trans_lt (pow_lt_pow_right_of_lt_one₀ hw0 hw1 (by norm_num))
  refine ⟨hw0, hw1, w188873, ⟨fun hlt => ?_, fun hlt => ?_⟩⟩
  · rw [← hQ, eq_sub_of_add_eq (w103708 he).symm]
    exact Valuation.map_sub_lt v (by rwa [Valuation.map_neg]) w763129
  · rw [w739702]
    exact Valuation.map_add_lt v (hQ ▸ hlt) w763129

private lemma w423011 (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1)
    (hD : v (4 * A ^ 3 + 27 * B ^ 2) ≠ 0) {x y : K} (hs : w523578 v A B x y)
    (hlt : v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x y ^ 2) :
    v (3 * x ^ 2 + A) = depth v A x y ∧ v y = depth v A x y ∧
      v ((3 * x ^ 2 + A) / (2 * y)) = 1 ∧ v (((3 * x ^ 2 + A) / (2 * y)) ^ 2 - 3 * x) < 1 ∧
      y ≠ 0 := by
  obtain ⟨hw0, -, -, hiff⟩ := w488862 h2 h3 hA hD hs
  have hE := hiff.1 hlt
  have hx1 := w391650 h3 hA hs
  set w := depth v A x y with hw
  have h4 := (w635479 (v := v) h2 h3).1
  have w315725 : v (4 * (3 * x) * y ^ 2) = v y ^ 2 := by
    rw [map_mul, map_mul, map_mul, map_pow, h4, h3, hx1, one_mul, one_mul, one_mul]
  have w917417 : v ((3 * x ^ 2 + A) ^ 2) = v (3 * x ^ 2 + A) ^ 2 := map_pow _ _ _
  have heq : v (3 * x ^ 2 + A) = v y := by
    rcases lt_trichotomy (v (3 * x ^ 2 + A)) (v y) with h | h | h
    · exfalso
      have hwy : w = v y := max_eq_right h.le
      have hl : v ((3 * x ^ 2 + A) ^ 2) < v (4 * (3 * x) * y ^ 2) := by
        rw [w917417, w315725]; exact pow_lt_pow_left₀ h zero_le two_ne_zero
      rw [Valuation.map_sub_eq_of_lt_right v hl, w315725, hwy] at hE
      exact lt_irrefl _ hE
    · exact h
    · exfalso
      have hwb : w = v (3 * x ^ 2 + A) := max_eq_left h.le
      have hl : v (4 * (3 * x) * y ^ 2) < v ((3 * x ^ 2 + A) ^ 2) := by
        rw [w917417, w315725]; exact pow_lt_pow_left₀ h zero_le two_ne_zero
      rw [Valuation.map_sub_eq_of_lt_left v hl, w917417, hwb] at hE
      exact lt_irrefl _ hE
  have hbw : v (3 * x ^ 2 + A) = w := by rw [hw, depth, heq, max_self]
  have hyw : v y = w := heq ▸ hbw
  have hy0 : y ≠ 0 := fun h => hw0.ne (by rw [← hyw, h, map_zero])
  refine ⟨hbw, hyw, ?_, ?_, hy0⟩
  · rw [map_div₀, map_mul, h2, one_mul, hbw, hyw, div_self hw0.ne']
  · have w739633 : (2 : K) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
    have e : ((3 * x ^ 2 + A) / (2 * y)) ^     2 - 3 * x =
        ((3 * x ^ 2 + A) ^ 2 - 4 * (3 * x)     * y ^ 2) / (2 * y) ^ 2 := by
      field_simp
      ring
    rw [e, map_div₀, map_pow, map_mul, h2,     one_mul, hyw]
    exact (div_lt_one₀ (pow_pos hw0 2)).2 hE

private lemma w538791 [DecidableEq K] {x₁ y₁ x₂ y₂ : K}
    (h₁ : y₁ ^ 2 = x₁ ^ 3 + A * x₁ + B) (h₂ : y₂ ^ 2 = x₂ ^ 3 + A * x₂ + B)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = -y₂)) {ℓ : K}
    (hℓ : ℓ = (w563940 A B).toAffine.slope x₁ x₂ y₁ y₂) :
    3 * x₁ ^ 2 + A - 2 * ℓ * y₁ = (x₁ - x₂) * (x₁ - (ℓ ^ 2 - x₁ - x₂)) ∧
      3 * x₂ ^ 2 + A - 2 * ℓ * y₂ = (x₂ - x₁) * (x₂ - (ℓ ^ 2 - x₁ - x₂)) := by
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ -y₂ := fun h => hxy ⟨rfl, h⟩
    have w315725 : y₁ = y₂ := by
      have hm : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination h₁ - h₂
      rcases mul_eq_zero.1 hm with h | h
      · linear_combination h
      · exact absurd (by linear_combination h) hy
    subst w315725
    have hy0 : y₁ ≠ 0 := fun h => hy (by rw [h, neg_zero])
    have hneg : (w563940 A B).toAffine.negY x₁ y₁ = -y₁ := by
      simp [Affine.negY, w563940]
    have w739633 : (2 : K) ≠ 0 := fun h => hy (by linear_combination y₁ * h)
    have w534591 : ℓ = (3 * x₁ ^ 2 + A) / (2 * y₁) := by
      rw [hℓ, Affine.slope_of_Y_ne rfl (by rw [hneg]; exact hy), hneg]
      congr 1
      · simp [w563940]
      · ring
    subst w534591
    constructor <;>
    · rw [sub_self, zero_mul]
      field_simp
      ring
  · have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
    rw [Affine.slope_of_X_ne hx] at hℓ
    subst hℓ
    constructor
    · field_simp
      linear_combination h₂ - h₁
    · field_simp
      linear_combination (x₁ - x₂) * (h₂ - h₁)

private lemma w808371 (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1)
    (hD : v (4 * A ^ 3 + 27 * B ^ 2) ≠ 0) {x₁ y₁ x₂ y₂ x₃ y₃ ℓ : K}
    (hs₁ : w523578 v A B x₁ y₁) (hs₂ : w523578 v A B x₂ y₂) (hs₃ : w523578 v A B x₃ y₃)
    (hx₃ : x₁ + x₂ + x₃ = ℓ ^ 2)
    (hl₁ : 3 * x₁ ^ 2 + A - 2 * ℓ * y₁ = (x₁ - x₂) * (x₁ - x₃))
    (hl₂ : 3 * x₂ ^ 2 + A - 2 * ℓ * y₂ = (x₂ - x₁) * (x₂ - x₃))
    (hw : depth v A x₂ y₂ = depth v A x₁ y₁)
    (w869464 : v (4 * A ^ 3 + 27 * B ^ 2) = depth v A x₁ y₁ ^ 2 ∨
      (v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x₁ y₁ ^ 2 ∧
        v ((3 * x₁ ^ 2 + A) / (2 * y₁) + (3 * x₂ ^ 2 + A) / (2 * y₂)) < 1)) : False := by
  obtain ⟨hw0, -, -, hiff⟩ := w488862 h2 h3 hA hD hs₁
  have hx1 := w391650 h3 hA hs₁
  have h12 := w140632 h2 h3 hA hs₁ hs₂
  have h13 := w140632 h2 h3 hA hs₁ hs₃
  have h23 := w140632 h2 h3 hA hs₂ hs₃
  have w497511 : v (3 * x₂ ^ 2 + A) ≤ depth v A x₁ y₁ := hw ▸ le_max_left _ _
  have w955454 : v y₂ ≤ depth v A x₁ y₁ := hw ▸ le_max_right _ _
  set w := depth v A x₁ y₁ with w381514
  have w805447 : v (3 * x₁ ^ 2 + A) ≤ w := le_max_left _ _
  have w967162 : v y₁ ≤ w := le_max_right _ _
  have hl : v ℓ ≤ 1 := by
    have w667311 : v (ℓ ^ 2) ≤ 1 := by
      rw [← hx₃]
      exact Valuation.map_add_le v (Valuation.map_add_le v hs₁.2.1 hs₂.2.1) hs₃.2.1
    rw [map_pow] at w667311
    exact not_lt.1 fun h => not_lt.2 w667311 (one_lt_pow₀ h two_ne_zero)
  have hd : v (x₁ - x₂) ≤ w := by
    have w951793 : v (2 * x₁) = 1 := by rw [map_mul, h2, hx1, one_mul]
    have hsum : v (x₁ + x₂) = 1 := by
      have e : x₁ + x₂ = 2 * x₁ - (x₁ - x₂) := by ring
      rw [e, Valuation.map_sub_eq_of_lt_left v (w951793 ▸ h12), w951793]
    have e : (3 * x₁ ^ 2 + A) - (3 * x₂ ^ 2 + A) = 3 * (x₁ - x₂) * (x₁ + x₂) := by ring
    have hle := Valuation.map_sub_le v w805447 w497511
    rwa [e, map_mul, map_mul, h3, hsum, one_mul, mul_one] at hle
  have hd' : v (x₂ - x₁) ≤ w := by rwa [Valuation.map_sub_swap]
  have h4 := (w635479 (v := v) h2 h3).1
  rcases w869464 with w750152 | ⟨hlt, w339905⟩
  · refine (hiff.2 ?_).ne w750152
    have e : (3 * x₁ ^ 2 + A) ^ 2 - 4 * (3 * x₁) * y₁ ^ 2 =
        (4 * ℓ * y₁) * (x₁ - x₂) * (x₁ - x₃) + (x₁ - x₂) * (x₁ - x₂) * (x₁ - x₃) ^ 2 -
          y₁ * y₁ * (4 * ((x₁ - x₂) + (x₁ - x₃))) := by
      linear_combination (3 * x₁ ^ 2 + A + 2 * ℓ * y₁ + (x₁ - x₂) * (x₁ - x₃)) * hl₁ -
        4 * y₁ ^ 2 * hx₃
    rw [e]
    refine Valuation.map_sub_lt v (Valuation.map_add_lt v ?_ ?_) ?_
    · rw [map_mul, map_mul]
      refine w344954 ?_ hd h13 hw0
      rw [map_mul, map_mul, h4, one_mul]
      exact (mul_le_of_le_one_left' hl).trans w967162
    · rw [map_mul, map_mul, map_pow]
      exact w344954 hd hd (pow_lt_one₀ zero_le h13 two_ne_zero) hw0
    · rw [map_mul, map_mul]
      refine w344954 w967162 w967162 ?_ hw0
      rw [map_mul, h4, one_mul]
      exact Valuation.map_add_lt v h12 h13
  · obtain ⟨hb1, hy1, -, -, w489840⟩ := w423011 h2 h3 hA hD hs₁ hlt
    obtain ⟨-, hy2, -, -, w338511⟩ := w423011 h2 h3 hA hD hs₂ (hw ▸ hlt)
    rw [hw] at hy2
    have w739633 : (2 : K) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
    have w740289 : ∀ {a b : K}, v a ≤ w → v b < 1 → v (a * b) < w := fun {a b} ha hb => by
      rw [map_mul]
      calc v a * v b ≤ w * v b := mul_le_mul_of_nonneg_right ha zero_le
        _ < w * 1 := mul_lt_mul_of_pos_left hb hw0
        _ = w := mul_one w
    have hq₁ : v ((3 * x₁ ^ 2 + A) / (2 * y₁) - ℓ) < 1 := by
      have e : (3 * x₁ ^ 2 + A) / (2 * y₁) - ℓ = ((x₁ - x₂) * (x₁ - x₃)) / (2 * y₁) := by
        rw [← hl₁]
        field_simp
      rw [e, map_div₀, show v (2 * y₁) = w by rw [map_mul, h2, one_mul, hy1]]
      exact (div_lt_one₀ hw0).2 (w740289 hd h13)
    have hq₂ : v ((3 * x₂ ^ 2 + A) / (2 * y₂) - ℓ) < 1 := by
      have e : (3 * x₂ ^ 2 + A) / (2 * y₂) - ℓ = ((x₂ - x₁) * (x₂ - x₃)) / (2 * y₂) := by
        rw [← hl₂]
        field_simp
      rw [e, map_div₀, show v (2 * y₂) = w by rw [map_mul, h2, one_mul, hy2]]
      exact (div_lt_one₀ hw0).2 (w740289 hd' h23)
    have w667311 : v (2 * ℓ) < 1 := by
      have e : 2 * ℓ = ((3 * x₁ ^ 2 + A) / (2 * y₁) + (3 * x₂ ^ 2 + A) / (2 * y₂)) -
          ((3 * x₁ ^ 2 + A) / (2 * y₁) - ℓ) - ((3 * x₂ ^ 2 + A) / (2 * y₂) - ℓ) := by ring
      rw [e]
      exact Valuation.map_sub_lt v (Valuation.map_sub_lt v w339905 hq₁) hq₂
    rw [map_mul, h2, one_mul] at w667311
    have e : 3 * x₁ ^ 2 + A = 2 * ℓ * y₁ + (x₁ - x₂) * (x₁ - x₃) := by linear_combination hl₁
    have hlt' : v (3 * x₁ ^ 2 + A) < w := by
      rw [e]
      refine Valuation.map_add_lt v ?_ (w740289 hd h13)
      rw [map_mul, map_mul, h2, one_mul, hy1]
      calc v ℓ * w < 1 * w := mul_lt_mul_of_pos_right w667311 hw0
        _ = w := one_mul w
    exact hlt'.ne hb1

private lemma w635685 (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1)
    (hD : v (4 * A ^ 3 + 27 * B ^ 2) ≠ 0) {x₁ y₁ x₂ y₂ : K}
    (hs₁ : w523578 v A B x₁ y₁) (hs₂ : w523578 v A B x₂ y₂)
    (w474289 : v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x₁ y₁ ^ 2)
    (w444107 : v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x₂ y₂ ^ 2) :
    v ((3 * x₁ ^ 2 + A) / (2 * y₁) - (3 * x₂ ^ 2 + A) / (2 * y₂)) < 1 ∨
      v ((3 * x₁ ^ 2 + A) / (2 * y₁) + (3 * x₂ ^ 2 + A) / (2 * y₂)) < 1 := by
  obtain ⟨-, -, hu₁, hq₁, -⟩ := w423011 h2 h3 hA hD hs₁ w474289
  obtain ⟨-, -, hu₂, hq₂, -⟩ := w423011 h2 h3 hA hD hs₂ w444107
  set s₁ := (3 * x₁ ^ 2 + A) / (2 * y₁)
  set s₂ := (3 * x₂ ^ 2 + A) / (2 * y₂)
  have hx := w140632 h2 h3 hA hs₁ hs₂
  have w728137 : v ((s₁ - s₂) * (s₁ + s₂)) < 1 := by
    have e : (s₁ - s₂) * (s₁ + s₂) = (s₁ ^ 2 - 3 * x₁) - (s₂ ^ 2 - 3 * x₂) + 3 * (x₁ - x₂) := by
      ring
    rw [e]
    refine Valuation.map_add_lt v (Valuation.map_sub_lt v hq₁ hq₂) ?_
    rwa [map_mul, h3, one_mul]
  by_cases h : v (s₁ - s₂) < 1
  · exact Or.inl h
  · right
    rw [map_mul] at w728137
    exact lt_of_le_of_lt (le_mul_of_one_le_left zero_le (not_lt.1 h)) w728137

private def w889024 (v : Valuation K ℤᵐ⁰) (A B r : K) : Prop :=
  ∃ x y : K, w523578 v A B x y ∧ v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x y ^ 2 ∧
    r = (3 * x ^ 2 + A) / (2 * y)

private lemma w504846 (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1)
    (hD : v (4 * A ^ 3 + 27 * B ^ 2) ≠ 0) {x₁ y₁ x₂ y₂ r : K}
    (hs₁ : w523578 v A B x₁ y₁) (hs₂ : w523578 v A B x₂ y₂)
    (w474289 : v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x₁ y₁ ^ 2)
    (w444107 : v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x₂ y₂ ^ 2)
    (hr : w889024 v A B r)
    (hiff : v ((3 * x₁ ^ 2 + A) / (2 * y₁) - r) < 1 ↔ v ((3 * x₂ ^ 2 + A) / (2 * y₂) - r) < 1) :
    v ((3 * x₁ ^ 2 + A) / (2 * y₁) - (3 * x₂ ^ 2 + A) / (2 * y₂)) < 1 := by
  by_cases h : v ((3 * x₁ ^ 2 + A) / (2 * y₁) - r) < 1
  · simpa using Valuation.map_sub_lt v h (hiff.1 h)
  · obtain ⟨x, y, hs, hlt, rfl⟩ := hr
    have h' := mt hiff.2 h
    have a₁ := (w635685 h2 h3 hA hD hs₁ hs w474289 hlt).resolve_left h
    have a₂ := (w635685 h2 h3 hA hD hs₂ hs w444107 hlt).resolve_left h'
    have e : (3 * x₁ ^ 2 + A) / (2 * y₁) - (3 * x₂ ^ 2 + A) / (2 * y₂) =
        ((3 * x₁ ^ 2 + A) / (2 * y₁) + (3 * x ^ 2 + A) / (2 * y)) -
          ((3 * x₂ ^ 2 + A) / (2 * y₂) + (3 * x ^ 2 + A) / (2 * y)) := by ring
    rw [e]
    exact Valuation.map_sub_lt v a₁ a₂

private lemma w603982 (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1) {n : ℕ}
    (w547519 : v (4 * A ^ 3 + 27 * B ^ 2) = WithZero.exp (-(n : ℤ))) {x y : K}
    (hs : w523578 v A B x y) :
    WithZero.exp (WithZero.log (depth v A x y)) = depth v A x y ∧
      WithZero.log (depth v A x y) < 0 ∧ -(n : ℤ) ≤ 2 * WithZero.log (depth v A x y) ∧
      (v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x y ^ 2 ↔
        -(n : ℤ) < 2 * WithZero.log (depth v A x y)) := by
  have hD : v (4 * A ^ 3 + 27 * B ^ 2) ≠ 0 := by rw [w547519]; exact WithZero.exp_ne_zero
  obtain ⟨hw0, hw1, hle, -⟩ := w488862 h2 h3 hA hD hs
  set w := depth v A x y
  have he : WithZero.exp (WithZero.log w) = w := WithZero.exp_log hw0.ne'
  have hsq : w ^ 2 = WithZero.exp (2 * WithZero.log w) := by
    rw [two_mul, WithZero.exp_add, he, sq]
  refine ⟨he, ?_, ?_, ?_⟩
  · rw [← he, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hw1
    exact hw1
  · rwa [w547519, hsq, WithZero.exp_le_exp] at hle
  · rw [w547519, hsq, WithZero.exp_lt_exp]

open Classical in
private def w273035 (v : Valuation K ℤᵐ⁰) (A B : K) (r x y : K) : ℕ :=
  2 * (-WithZero.log (depth v A x y)).toNat - if v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x y ^ 2 ∧
    v ((3 * x ^ 2 + A) / (2 * y) - r) < 1 then 1 else 0

private lemma w729466 (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1) {n : ℕ}
    (w547519 : v (4 * A ^ 3 + 27 * B ^ 2) = WithZero.exp (-(n : ℤ))) {r x y : K}
    (hs : w523578 v A B x y) : 0 < w273035 v A B r x y ∧ w273035 v A B r x y ≤ n := by
  obtain ⟨-, hL, hle, hlt⟩ := w603982 h2 h3 hA w547519 hs
  have hi : ((-WithZero.log (depth v A x y)).toNat : ℤ) = -WithZero.log (depth v A x y) :=
    Int.toNat_of_nonneg (by omega)
  unfold w273035
  split_ifs with h
  · have := hlt.1 h.1
    omega
  · omega

private lemma w769709 (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1) {n : ℕ}
    (w547519 : v (4 * A ^ 3 + 27 * B ^ 2) = WithZero.exp (-(n : ℤ))) {r x₁ y₁ x₂ y₂ : K}
    (hs₁ : w523578 v A B x₁ y₁) (hs₂ : w523578 v A B x₂ y₂)
    (h : w273035 v A B r x₁ y₁ = w273035 v A B r x₂ y₂) :
    depth v A x₂ y₂ = depth v A x₁ y₁ ∧
      (v (4 * A ^ 3 + 27 * B ^ 2) = depth v A x₁ y₁ ^ 2 ∨
        (v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x₁ y₁ ^ 2 ∧
          v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x₂ y₂ ^ 2 ∧
          (v ((3 * x₁ ^ 2 + A) / (2 * y₁) - r) < 1 ↔
            v ((3 * x₂ ^ 2 + A) / (2 * y₂) - r) < 1))) := by
  obtain ⟨e₁, hL₁, -, -⟩ := w603982 h2 h3 hA w547519 hs₁
  obtain ⟨e₂, hL₂, -, -⟩ := w603982 h2 h3 hA w547519 hs₂
  have hD : v (4 * A ^ 3 + 27 * B ^ 2) ≠ 0 := by rw [w547519]; exact WithZero.exp_ne_zero
  have hle₁ := (w488862 h2 h3 hA hD hs₁).2.2.1
  set L₁ := WithZero.log (depth v A x₁ y₁)
  set L₂ := WithZero.log (depth v A x₂ y₂)
  have hi₁ : ((-L₁).toNat : ℤ) = -L₁ := Int.toNat_of_nonneg (by omega)
  have hi₂ : ((-L₂).toNat : ℤ) = -L₂ := Int.toNat_of_nonneg (by omega)
  unfold w273035 at h
  have hc : L₁ = L₂ ∧ ((v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x₁ y₁ ^ 2 ∧
      v ((3 * x₁ ^ 2 + A) / (2 * y₁) - r) < 1) ↔ (v (4 * A ^ 3 + 27 * B ^ 2) <
        depth v A x₂ y₂ ^ 2 ∧ v ((3 * x₂ ^ 2 + A) / (2 * y₂) - r) < 1)) := by
    split_ifs at h with c₁ c₂ c₂
    · exact ⟨by omega, iff_of_true c₁ c₂⟩
    · omega
    · omega
    · exact ⟨by omega, iff_of_false c₁ c₂⟩
  have hw : depth v A x₂ y₂ = depth v A x₁ y₁ := by rw [← e₁, ← e₂, hc.1]
  refine ⟨hw, or_iff_not_imp_left.2 fun hE => ?_⟩
  have d₁ := lt_of_le_of_ne hle₁ hE
  have d₂ : v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x₂ y₂ ^ 2 := hw ▸ d₁
  exact ⟨d₁, d₂, fun c => (hc.2.1 ⟨d₁, c⟩).2, fun c => (hc.2.2 ⟨d₂, c⟩).2⟩

private lemma w585481 {x y : K} (h : (w563940 A B).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + A * x + B := by
  have he := h.1
  rw [Affine.equation_iff] at he
  simpa [w563940] using he

open Classical in
private def w046734 [DecidableEq K] (v : Valuation K ℤᵐ⁰) (A B : K) (r : K) :
    (w563940 A B).toAffine.Point → ℕ
  | .zero => 0
  | .some x y _ => if v x ≤ 1 ∧ v y < 1 ∧ v (3 * x ^ 2 + A) < 1 then w273035 v A B r x y else 0

private lemma w956975 [DecidableEq K] (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1)
    {n : ℕ} (w547519 : v (4 * A ^ 3 + 27 * B ^ 2) = WithZero.exp (-(n : ℤ))) (r : K)
    (P : (w563940 A B).toAffine.Point) :
    (w046734 v A B r P = 0 ↔ ¬ w829429 v P) ∧ w046734 v A B r P ≤ n := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨iff_of_true rfl id, Nat.zero_le n⟩
  · by_cases hP : v x ≤ 1 ∧ v y < 1 ∧ v (3 * x ^ 2 + A) < 1
    · have hc := w729466 h2 h3 hA w547519 (r := r) ⟨w585481 h, hP⟩
      simp only [w046734, ite_eq_left hP]
      exact ⟨iff_of_false hc.1.ne' (not_not.2 hP), hc.2⟩
    · simp only [w046734, ite_eq_right hP]
      exact ⟨iff_of_true trivial hP, Nat.zero_le n⟩

private lemma w228644 [DecidableEq K]
    (hsub : ∀ P Q : (w563940 A B).toAffine.Point, ¬ w829429 v P →
      ¬ w829429 v Q → ¬ w829429 v (P - Q))
    (h2 : v 2 = 1) (h3 : v 3 = 1) (hA : v A = 1) {n : ℕ}
    (w547519 : v (4 * A ^ 3 + 27 * B ^ 2) = WithZero.exp (-(n : ℤ))) {r : K}
    (hr : ∀ x y : K, w523578 v A B x y → v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x y ^ 2 →
      w889024 v A B r)
    (P Q : (w563940 A B).toAffine.Point)
    (hPQ : w046734 v A B r P = w046734 v A B r Q) : ¬ w829429 v (P - Q) := by
  have w785456 := w956975 h2 h3 hA w547519 r P
  have sQ := w956975 h2 h3 hA w547519 r Q
  by_cases hP : w829429 v P
  swap
  · exact hsub P Q hP (sQ.1.1 (hPQ ▸ w785456.1.2 hP))
  have hQ : w829429 v Q := not_not.1 fun hQ => w785456.1.1 (hPQ.trans (sQ.1.2 hQ)) hP
  have hD : v (4 * A ^ 3 + 27 * B ^ 2) ≠ 0 := by rw [w547519]; exact WithZero.exp_ne_zero
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact hP.elim
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact hQ.elim
  have hs₁ : w523578 v A B x₁ y₁ := ⟨w585481 h₁, hP⟩
  have hs₂ : w523578 v A B x₂ y₂ := ⟨w585481 h₂, hQ⟩
  have w195095 : w273035 v A B r x₁ y₁ = w273035 v A B r x₂ y₂ := by
    simp only [w046734] at hPQ
    rwa [ite_eq_left hs₁.2, ite_eq_left hs₂.2] at hPQ
  obtain ⟨hw, w869464⟩ := w769709 h2 h3 hA w547519 hs₁ hs₂ w195095
  have hneg : (w563940 A B).toAffine.negY x₂ y₂ = -y₂ := by
    simp [Affine.negY, w563940]
  rw [sub_eq_add_neg, Affine.Point.neg_some]
  by_cases hxy : x₁ = x₂ ∧ y₁ = (w563940 A B).toAffine.negY x₂
      ((w563940 A B).toAffine.negY x₂ y₂)
  · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    exact id
  have e₃ := w585481
    (Affine.nonsingular_add h₁ ((Affine.nonsingular_neg ..).mpr h₂) hxy)
  rw [Affine.Point.add_some hxy]
  intro h3s
  rw [Affine.negY_negY] at hxy
  have hxy' : ¬(x₁ = x₂ ∧ y₁ = -(w563940 A B).toAffine.negY x₂ y₂) := by
    rwa [hneg, neg_neg]
  set ℓ := (w563940 A B).toAffine.slope x₁ x₂ y₁ ((w563940 A B).toAffine.negY x₂ y₂)
    with hℓ
  have hX : (w563940 A B).toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by simp [w563940]
  have w977972 : v ((w563940 A B).toAffine.addX x₁ x₂ ℓ) ≤ 1 ∧
      v ((w563940 A B).toAffine.addY x₁ x₂ y₁ ℓ) < 1 ∧
      v (3 * (w563940 A B).toAffine.addX x₁ x₂ ℓ ^ 2 + A) < 1 := h3s
  rw [hX] at w977972 e₃
  have e₂' : (w563940 A B).toAffine.negY x₂ y₂ ^ 2 = x₂ ^ 3 + A * x₂ + B := by
    rw [hneg, neg_sq]
    exact hs₂.1
  obtain ⟨hl₁, hl₂⟩ := w538791 hs₁.1 e₂' hxy' hℓ
  have w623010 : w523578 v A B x₂ ((w563940 A B).toAffine.negY x₂ y₂) := by
    rw [hneg]
    exact ⟨by rw [neg_sq]; exact hs₂.1, hQ.1, by rw [Valuation.map_neg]; exact hQ.2.1, hQ.2.2⟩
  refine w808371 h2 h3 hA hD hs₁ w623010 ⟨e₃, w977972⟩ (by ring) hl₁ hl₂ ?_ ?_
  · rw [hneg, ← hw]
    simp only [depth, Valuation.map_neg]
  · rcases w869464 with h | ⟨w474289, w444107, hiff⟩
    · exact Or.inl h
    · refine Or.inr ⟨w474289, ?_⟩
      have w949505 := w504846 h2 h3 hA hD hs₁ hs₂ w474289 w444107 (hr x₁ y₁ hs₁ w474289) hiff
      rw [hneg]
      have e : (3 * x₁ ^ 2 + A) / (2 * y₁) + (3 * x₂ ^ 2 + A) / (2 * -y₂) =
          (3 * x₁ ^ 2 + A) / (2 * y₁) - (3 * x₂ ^ 2 + A) / (2 * y₂) := by
        rw [mul_neg, div_neg, ← sub_eq_add_neg]
      rwa [e]

theorem w593170 : w529845 := by
  intro hsub K _ _ v A B h2 h3 hA hB n w547519 P
  have w117265 := hsub K v A B h2 h3 hA.le hB
  obtain ⟨r, hr⟩ : ∃ r : K, ∀ x y : K, w523578 v A B x y →
      v (4 * A ^ 3 + 27 * B ^ 2) < depth v A x y ^ 2 → w889024 v A B r := by
    by_cases h : ∃ r, w889024 v A B r
    · obtain ⟨r, hr⟩ := h
      exact ⟨r, fun _ _ _ _ => hr⟩
    · exact ⟨0, fun x y hs hlt => absurd ⟨_, x, y, hs, hlt, rfl⟩ h⟩
  have h0 : ¬ w829429 v (0 : (w563940 A B).toAffine.Point) := id
  have w239453 : ∀ R : (w563940 A B).toAffine.Point, ¬ w829429 v R →
      ∀ c : ℕ, ¬ w829429 v (c • R) := by
    intro R hR c
    induction c with
    | zero => rw [zero_smul]; exact h0
    | succ c ih =>
      rw [succ_nsmul, ← sub_neg_eq_add]
      exact w117265 _ _ ih (by rw [← zero_sub]; exact w117265 _ _ h0 hR)
  have main : ∀ a b : ℕ, a < b → b < n + 2 →
      w046734 v A B r (a • P) = w046734 v A B r (b • P) →
      ¬ w829429 v ((n + 2).factorial • P) := by
    intro a b hab hb he
    have hm := w228644 w117265 h2 h3 hA w547519 hr (b • P) (a • P) he.symm
    have e : b • P - a • P = (b - a) • P := by
      rw [show b • P = (b - a) • P + a • P by rw [← add_nsmul, Nat.sub_add_cancel hab.le],
        add_sub_cancel_right]
    rw [e] at hm
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hab) (show b - a ≤ n + 2 by omega)
    rw [hc, mul_comm, mul_smul]
    exact w239453 _ hm c
  obtain ⟨j, hj, k, hk, w713276, hjk⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (n + 2)) (t := Finset.range (n + 1)) (by simp)
    (f := fun m : ℕ => w046734 v A B r (m • P))
    (fun m _ => Finset.mem_range.2 (Nat.lt_succ_of_le (w956975 h2 h3 hA w547519 r _).2))
  simp only [Finset.mem_range] at hj hk
  rcases lt_or_gt_of_ne w713276 with h | h
  · exact main j k h hk hjk
  · exact main k j h hj hjk.symm

end w387988
