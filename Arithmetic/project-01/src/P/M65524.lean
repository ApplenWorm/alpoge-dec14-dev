module
public import P.M22359

namespace w387988

open w351061 NumberField Real Module

private lemma v715443 {δ : ℝ} (hδ : 0 < δ) : 0 < δ / (36 + 5 * δ) := by
  positivity

private lemma w664661 {δ : ℝ} (hδ : 0 < δ) : δ / (36 + 5 * δ) < 1 / 5 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma w944017 {δ M Z c : ℝ} (hδ : 0 < δ)
    (h : (1 - 5 * (δ / (36 + 5 * δ))) / 6 * M ≤ (1 + δ / (36 + 5 * δ)) * Z + c) :
    M ≤ (6 + δ) * Z + (36 + 5 * δ) / 6 * c := by
  have hpos : 0 < 36 + 5 * δ := by positivity
  have hl : (1 - 5 * (δ / (36 + 5 * δ))) / 6 * M = 6 * M / (36 + 5 * δ) := by
    field_simp
    ring
  have hr : (1 + δ / (36 + 5 * δ)) * Z = (36 + 6 * δ) * Z / (36 + 5 * δ) := by
    field_simp
    ring
  rw [hl, hr, div_le_iff₀ hpos] at h
  · rw [add_mul, div_mul_cancel₀ _ hpos.ne'] at h
    nlinarith

private lemma w441119 (F : Type) [Field F] [NumberField F] :
    0 ≤ log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

private lemma w403573 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (h4 : W.c₄ ≠ 0) (w911673 : W.c₆ ≠ 0) :
    w420111 W / 1728 ≠ 0 ∧ w420111 W / 1728 ≠ 1 := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  refine ⟨div_ne_zero (div_ne_zero (pow_ne_zero 3 h4) hΔ) h1728, fun h => w911673 ?_⟩
  rw [w420111, div_div, div_eq_one_iff_eq (mul_ne_zero hΔ h1728)] at h
  have hr := W.c_relation
  have h2 : W.c₆ ^ 2 = 0 := by linear_combination h + hr
  exact pow_eq_zero_iff (by norm_num) |>.mp h2

private lemma w857768 {F : Type} [Field F] [NumberField F] (hN : w103668)
    (W : WeierstrassCurve F) (hW : W.Δ ≠ 0) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c)
    (hx : ∀ x : F, x ≠ 0 → x ≠ 1 → ht x ≤ (1 + δ / (36 + 5 * δ)) * w647290 x + c) :
    w021869 W ≤ (6 + δ) * (w372971 W + 9) + (36 + 5 * δ) / 6 * c := by
  have hB : -(1 + δ / (36 + 5 * δ)) * log 2 ≤ c := by
    have h0 : 0 ≤ (1 + δ / (36 + 5 * δ)) * log 2 :=
      mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
    linarith
  apply w944017 hδ
  exact hN F W _ c hW (v715443 hδ) (w664661 hδ) hB fun h4 w911673 =>
    hx _ (w403573 W hW h4 w911673).1 (w403573 W hW h4 w911673).2

private lemma w012086 {m : ℕ} {δ : ℝ} (hδ : δ = 1 / ((m : ℝ) + 1)) :
    1 / ((w865801 m : ℝ) + 1) = δ / (36 + 5 * δ) := by
  subst hδ
  unfold w865801
  push_cast
  field_simp
  ring

private lemma w553434 {m : ℕ} {δ : ℝ} (hδ : δ = 1 / ((m : ℝ) + 1)) :
    1 / ((w108976 m : ℝ) + 1) = 12 * δ / (36 + 5 * (12 * δ)) := by
  subst hδ
  unfold w108976
  push_cast
  field_simp
  ring

private lemma w005580 {m : ℕ} : 0 < 1 / ((m : ℝ) + 1) ∧ 1 / ((m : ℝ) + 1) ≤ 1 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  linarith

private lemma w869323 : log (1729 : ℝ) ≤ 11 := by
  have h2 : log (1729 : ℝ) ≤ log ((2 : ℝ) ^ 11) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h2
  have := Real.log_two_lt_d9
  push_cast at h2
  linarith

private lemma w710939 (hN : w103668) (A : ℕ → ℕ → ℕ)
    (hA : ∀ d t : ℕ, w588642 d (1 / ((t : ℝ) + 1)) (A d t)) :
    w226850 (w923415 A) := by
  intro d m F _ _ hd W hW
  obtain ⟨hδ, hδ1⟩ := w005580 (m := m)
  set δ : ℝ := 1 / ((m : ℝ) + 1) with w930953
  set L : ℝ := log |(discr F : ℝ)| with hL
  have hD : 0 ≤ L := w441119 F
  set a : ℝ := (A d (w865801 m) : ℝ) with ha
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hc : 0 ≤ a * (1 + L) := mul_nonneg ha0 (by linarith)
  have h := w857768 hN W hW hδ hc fun x hx0 hx1 => by
    have h1 := hA d (w865801 m) F hd x hx0 hx1
    rwa [w012086 w930953] at h1
  have hk : (36 + 5 * δ) / 6 * (a * (1 + L)) ≤ 7 * (a * (1 + L)) :=
    mul_le_mul_of_nonneg_right (by linarith) hc
  have w004267 : (6 + δ) * 9 ≤ 84 * (1 + L) := by nlinarith
  unfold w923415
  push_cast
  nlinarith

private lemma w305082 (hN : w103668) (hF : w567880)
    (A : ℕ → ℕ → ℕ) (hA : ∀ d t : ℕ, w588642 d (1 / ((t : ℝ) + 1)) (A d t)) :
    w948411 (w400058 A) := by
  intro d m F _ _ hd W hW
  obtain ⟨hδ, hδ1⟩ := w005580 (m := m)
  set δ : ℝ := 1 / ((m : ℝ) + 1) with w930953
  set L : ℝ := log |(discr F : ℝ)| with hL
  have hD : 0 ≤ L := w441119 F
  set a : ℝ := (A d (w108976 m) : ℝ) with ha
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hc : 0 ≤ a * (1 + L) := mul_nonneg ha0 (by linarith)
  have h := w857768 hN W hW (by positivity : 0 < 12 * δ) hc fun x hx0 hx1 => by
    have h1 := hA d (w108976 m) F hd x hx0 hx1
    rwa [w553434 w930953] at h1
  have hf := hF F W hW
  have hl := w869323
  have hk : (36 + 5 * (12 * δ)) / 6 * (a * (1 + L)) ≤ 16 * (a * (1 + L)) :=
    mul_le_mul_of_nonneg_right (by linarith) hc
  have w004267 : (6 + 12 * δ) * 9 + 11 ≤ 288 * (1 + L) := by nlinarith
  unfold w400058
  push_cast
  nlinarith

public theorem w653331 : w877193 := by
  intro hN hF A hA
  exact ⟨w710939 hN A hA, w305082 hN hF A hA⟩

end w387988
