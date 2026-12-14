import Mathlib
import P.M62824
import P.M13907
import P.M54329
import P.M30804

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace w733392.C.w575666

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem w729492 (j : ℕ) : ‖((j : ℂ)) ^ 2‖ = (j : ℝ) ^ 2 := by
  rw [norm_pow, Complex.norm_natCast]

theorem w060964 (e w r : ℂ) (t R : ℝ) (hR : 2 ≤ R) (ht : 0 ≤ t) (hr : ‖r‖ ≤ R)
    (he : ‖e‖ ≤ t ^ 2) (hw : ‖w‖ ≤ 2 * t) (w733085 : 15 * (t * R) ≤ 2) :
    ‖w260479 e w r - 2 * (1 + r)‖ ≤ 15 * R * t := by
  have w221876 : 0 ≤ R := by linarith
  have w462619 : 0 ≤ t * R := mul_nonneg ht w221876
  have hq : ‖e * r‖ ≤ t ^ 2 * R := by
    rw [norm_mul]; exact mul_le_mul he hr (norm_nonneg _) (by positivity)
  have w038255 : t ≤ 1 / 15 := by nlinarith
  have w423175 : t ^ 2 * R ≤ 2 / 225 := by nlinarith
  have hq' : ‖e * r‖ ≤ 2 / 225 := hq.trans w423175
  have w813849 : (9 / 10 : ℝ) ≤ ‖1 - e * r‖ := by
    have := norm_sub_norm_le (1 : ℂ) (e * r)
    rw [norm_one] at this; linarith
  have w713276 : 1 - e * r ≠ 0 := by
    intro h; rw [h, norm_zero] at w813849; norm_num at w813849
  have eq : w260479 e w r - 2 * (1 + r) =
      (2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2) + 4 * w * r) / (1 - e * r) ^ 2 := by
    unfold w260479; field_simp; ring
  have w985840 : ‖3 * (e * r) - (e * r) ^ 2‖ ≤ 4 * (t ^ 2 * R) := by
    calc ‖3 * (e * r) - (e * r) ^ 2‖ ≤ ‖3 * (e * r)‖ + ‖(e * r) ^ 2‖ := norm_sub_le _ _
      _ = 3 * ‖e * r‖ + ‖e * r‖ ^ 2 := by rw [norm_mul, norm_pow]; norm_num
      _ ≤ 4 * (t ^ 2 * R) := by nlinarith [norm_nonneg (e * r)]
  have h1r : ‖1 + r‖ ≤ 1 + R := by
    calc ‖1 + r‖ ≤ ‖(1 : ℂ)‖ + ‖r‖ := norm_add_le _ _
      _ ≤ 1 + R := by rw [norm_one]; linarith
  have hN1 : ‖2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2)‖ ≤ 2 * (1 + R) * (4 * (t ^ 2 * R)) := by
    rw [norm_mul, norm_mul]
    have : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [this]
    apply mul_le_mul (mul_le_mul_of_nonneg_left h1r (by norm_num)) w985840 (norm_nonneg _)
      (by positivity)
  have hN2 : ‖4 * w * r‖ ≤ 4 * (2 * t) * R := by
    rw [norm_mul, norm_mul]
    have : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [this]
    apply mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num)) hr (norm_nonneg _)
      (by positivity)
  have w740289 : 2 * (1 + R) * (4 * (t ^ 2 * R)) ≤ 8 / 5 * (t * R) := by
    have h1 : t * (1 + R) ≤ 1 / 5 := by nlinarith
    nlinarith
  have hN : ‖2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2) + 4 * w * r‖ ≤ 48 / 5 * (t * R) := by
    calc _ ≤ ‖2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2)‖ + ‖4 * w * r‖ := norm_add_le _ _
      _ ≤ 48 / 5 * (t * R) := by linarith
  rw [eq, norm_div, norm_pow]
  have hd : (81 / 100 : ℝ) ≤ ‖1 - e * r‖ ^ 2 := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem w697973 (l : ℂ) (hl : l ≠ 0) (w239942 : l ≠ 1) (T : (w651222 l).toAffine.Point) (hT : T ≠ 0)
    (w254762 : w972207 T ≠ 0) (n : ℕ) (η : ℝ) (w458178 : 0 ≤ η) (hK : 30 * (n : ℝ) ^ 2 * η ≤ 2)
    (he : ‖l * (w972207 T)⁻¹ ^ 2‖ ≤ η ^ 2) (hw : ‖v150566 l * (w972207 T)⁻¹‖ ≤ 2 * η) (i : ℕ)
    (hi : i + 1 ≤ n) :
    (2 * ‖w687699 T i - (i : ℂ) ^ 2‖ ≤ (i : ℝ) * ((i : ℝ) - 1) * (30 * (n : ℝ) ^ 2 * η) ∧
        (i • T ≠ 0 → w972207 (i • T) ≠ 0)) ∧
      (2 * ‖w687699 T (i + 1) - ((i + 1 : ℕ) : ℂ) ^ 2‖ ≤
          ((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) - 1) * (30 * (n : ℝ) ^ 2 * η) ∧
        ((i + 1) • T ≠ 0 → w972207 ((i + 1) • T) ≠ 0)) ∧
      ‖(w687699 T (i + 1) - ((i + 1 : ℕ) : ℂ) ^ 2) - (w687699 T i - (i : ℂ) ^ 2)‖ ≤
        (i : ℝ) * (30 * (n : ℝ) ^ 2 * η) := by
  induction i with
  | zero =>
    refine ⟨⟨?_, fun h => absurd (zero_nsmul T) h⟩, ⟨?_, fun _ => by simpa using w254762⟩, ?_⟩
    · rw [w973001]; simp
    · rw [zero_add, w567117 T w254762]; simp
    · rw [zero_add, w567117 T w254762, w973001]; simp
  | succ k ih =>
    obtain ⟨⟨hk, -⟩, ⟨w578897, w676633⟩, hd⟩ := ih (by omega)
    have hn1 : ((k + 1 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hi
    have c1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have c2 : ((k + 1 + 1 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
    have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [c2] at hn1
    rw [c1] at w578897
    have hK0 : 0 ≤ 30 * (n : ℝ) ^ 2 * η := by positivity
    have hR : (2 : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
    have hrn : ‖w687699 T (k + 1)‖ ≤ 2 * (n : ℝ) ^ 2 := by
      have h1 : ‖w687699 T (k + 1)‖ ≤
          ‖w687699 T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2‖ + ‖((k + 1 : ℕ) : ℂ) ^ 2‖ := by
        calc ‖w687699 T (k + 1)‖ = ‖(w687699 T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2) + ((k + 1 : ℕ) : ℂ) ^ 2‖ := by
              rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      rw [w729492, c1] at h1
      nlinarith [norm_nonneg (w687699 T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)]
    have w713276 : w972207 ((k + 1) • T) * w972207 T ≠ l := by
      intro h
      by_cases hx : w972207 ((k + 1) • T) = 0
      · rw [hx, zero_mul] at h; exact hl h.symm
      · have h1 : l * (w972207 T)⁻¹ ^ 2 * w687699 T (k + 1) = 1 := by
          unfold w687699
          have e : l * (w972207 T)⁻¹ ^ 2 * (w972207 T * (w972207 ((k + 1) • T))⁻¹) =
              l / (w972207 ((k + 1) • T) * w972207 T) := by
            field_simp
            try ring
          rw [e, div_eq_one_iff_eq (mul_ne_zero hx w254762)]
          exact h.symm
        have hlt : ‖l * (w972207 T)⁻¹ ^ 2 * w687699 T (k + 1)‖ < 1 := by
          rw [norm_mul]
          calc _ ≤ η ^ 2 * (2 * (n : ℝ) ^ 2) := mul_le_mul he hrn (norm_nonneg _) (by positivity)
            _ < 1 := by nlinarith
        rw [h1, norm_one] at hlt
        exact lt_irrefl _ hlt
    obtain ⟨nz, hrec⟩ := w401840 l hl w239942 ((k + 1) • T) T hT w254762 w676633 w713276
    have e2 : (k + 1 + 1) • T = (k + 1) • T + T := succ_nsmul T (k + 1)
    have w235375 : k • T = (k + 1) • T - T := by rw [succ_nsmul, add_sub_cancel_right]
    have w078054 : w687699 T (k + 1 + 1) + w687699 T k =
        w260479 (l * (w972207 T)⁻¹ ^ 2) (v150566 l * (w972207 T)⁻¹) (w687699 T (k + 1)) := by
      unfold w687699; rw [e2, w235375]; exact hrec
    have hE := w060964 (l * (w972207 T)⁻¹ ^ 2) (v150566 l * (w972207 T)⁻¹) (w687699 T (k + 1)) η (2 * (n : ℝ) ^ 2)
      hR w458178 hrn he hw (by nlinarith)
    have key : (w687699 T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) - (w687699 T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2) =
        ((w687699 T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2) - (w687699 T k - (k : ℂ) ^ 2)) +
          (w260479 (l * (w972207 T)⁻¹ ^ 2) (v150566 l * (w972207 T)⁻¹) (w687699 T (k + 1)) - 2 * (1 + w687699 T (k + 1))) := by
      rw [← w078054]; push_cast; ring
    have hdiff : ‖(w687699 T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) -
        (w687699 T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)‖ ≤ ((k : ℝ) + 1) * (30 * (n : ℝ) ^ 2 * η) := by
      rw [key]
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ (k : ℝ) * (30 * (n : ℝ) ^ 2 * η) + 15 * (2 * (n : ℝ) ^ 2) * η := add_le_add hd hE
        _ = ((k : ℝ) + 1) * (30 * (n : ℝ) ^ 2 * η) := by ring
    have w631905 : ‖w687699 T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2‖ ≤
        ‖(w687699 T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) - (w687699 T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)‖ +
          ‖w687699 T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2‖ := by
      calc _ = ‖((w687699 T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) -
            (w687699 T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)) + (w687699 T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)‖ := by
              rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    refine ⟨⟨?_, w676633⟩, ⟨?_, by rw [e2]; exact nz⟩, ?_⟩
    · rw [c1]; exact w578897
    · rw [c2]; nlinarith
    · rw [c1]; exact hdiff

end

end w733392.C.w575666

namespace w733392.C

open WeierstrassCurve.Affine

theorem w674832 : w890476 := by
  intro l hl w239942 T n hn w517172 hT
  by_cases w254762 : w972207 T = 0
  · rw [w254762, norm_zero]; positivity
  by_contra hcon
  have w533221 : 15 * (n : ℝ) ^ 2 * max 1 ‖l‖ < ‖w972207 T‖ := lt_of_not_ge hcon
  have hm1 : (1 : ℝ) ≤ max 1 ‖l‖ := le_max_left _ _
  have hml : ‖l‖ ≤ max 1 ‖l‖ := le_max_right _ _
  have hx0 : 0 < ‖w972207 T‖ := norm_pos_iff.mpr w254762
  have hu : ‖(w972207 T)⁻¹‖ = ‖w972207 T‖⁻¹ := norm_inv _
  have hu0 : 0 ≤ ‖(w972207 T)⁻¹‖ := norm_nonneg _
  have w458178 : 0 ≤ max 1 ‖l‖ * ‖(w972207 T)⁻¹‖ := by positivity
  have hnpos : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK : 30 * (n : ℝ) ^ 2 * (max 1 ‖l‖ * ‖(w972207 T)⁻¹‖) ≤ 2 := by
    have e : 30 * (n : ℝ) ^ 2 * (max 1 ‖l‖ * ‖(w972207 T)⁻¹‖) = (30 * (n : ℝ) ^ 2 * max 1 ‖l‖) / ‖w972207 T‖ := by
      rw [hu]; field_simp
    rw [e, div_le_iff₀ hx0]
    nlinarith
  have he : ‖l * (w972207 T)⁻¹ ^ 2‖ ≤ (max 1 ‖l‖ * ‖(w972207 T)⁻¹‖) ^ 2 := by
    rw [norm_mul, norm_pow, mul_pow]
    have h1 : ‖l‖ ≤ max 1 ‖l‖ ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hw : ‖v150566 l * (w972207 T)⁻¹‖ ≤ 2 * (max 1 ‖l‖ * ‖(w972207 T)⁻¹‖) := by
    rw [norm_mul, v150566, norm_neg]
    have h1 : ‖1 + l‖ ≤ 2 * max 1 ‖l‖ := by
      calc ‖1 + l‖ ≤ ‖(1 : ℂ)‖ + ‖l‖ := norm_add_le _ _
        _ ≤ 2 * max 1 ‖l‖ := by rw [norm_one]; linarith
    calc ‖1 + l‖ * ‖(w972207 T)⁻¹‖ ≤ 2 * max 1 ‖l‖ * ‖(w972207 T)⁻¹‖ := mul_le_mul_of_nonneg_right h1 hu0
      _ = _ := by ring
  obtain ⟨-, ⟨h, -⟩, -⟩ := w575666.w697973 l hl w239942 T hT w254762 n _ w458178 hK he hw (n - 1) (by omega)
  rw [Nat.sub_add_cancel hn, w575666.w795128 T n w517172, zero_sub, norm_neg,
    w575666.w729492] at h
  have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left hK hnn
  nlinarith

end w733392.C
