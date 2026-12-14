import Mathlib
import P.M11339
import P.M54433
import P.M88524
import P.M26999

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Complex Metric

namespace w099071.A.w459004

theorem w672926 (μ : ℕ) : sig μ * (4 * ((μ : ℝ) + 1)) ^ (3 * (μ + 1) ^ 2) = 1 / 2 := by
  unfold sig
  have : (0 : ℝ) < (4 * ((μ : ℝ) + 1)) ^ (3 * (μ + 1) ^ 2) := by positivity
  field_simp

end w099071.A.w459004

namespace w099071.A

open w099071.A.w459004

theorem w494923 (w501297 : w190505) (h2b : w078340) : w029086 := by
  intro μ κ ρ f t s hρ w039027 hs w743125 hnz z hz
  have w133331 := w039027
  obtain ⟨hκ, hdiff, w702372, w308160, w191378, -⟩ := w133331
  set θ := v384309 μ κ with w606571
  have hθ : 0 < θ := w341088 μ κ hκ
  have w212041 : θ * (16 * κ * 8 ^ (μ + 1)) = 1 := w364915 μ κ hκ
  have w398280 := w615567 μ κ hκ
  have w534937 : θ ≤ 1 / 16 := by nlinarith
  have w376869 : (1 : ℝ) ≤ 8 ^ (μ + 1) := one_le_pow₀ (by norm_num)
  have w315482 : κ * θ ≤ 1 / 16 := by nlinarith
  set L : ℝ := 4 * ((μ : ℝ) + 1) with hL
  have w229907 : 4 ≤ L := by rw [hL]; have : (0 : ℝ) ≤ μ := Nat.cast_nonneg μ; linarith
  have w831488 : 1 < L := by linarith
  have hσ : 0 < sig μ := by unfold sig; positivity
  obtain ⟨i, hi, w926297⟩ := h2b Unit (fun _ => Fin (μ + 1)) (fun _ l => ‖w046811 (l : ℕ) f t‖)
    (fun _ l => ((l : ℕ) : ℤ)) L ((μ + 1) ^ 2) (Real.log (sig μ * s)) (fun _ _ => norm_nonneg _)
    (fun _ a b h => Fin.ext (by simpa using h)) w831488 (by simp)
  set s' : ℝ := sig μ * s * L ^ (3 * i) with hs'
  have w354342 : Real.exp (Real.log (sig μ * s) + 3 * (i : ℝ) * Real.log L) = s' := by
    rw [Real.exp_add, Real.exp_log (by positivity)]
    have : 3 * (i : ℝ) * Real.log L = ((3 * i : ℕ) : ℝ) * Real.log L := by push_cast; ring
    rw [this, Real.exp_nat_mul, Real.exp_log (by linarith)]
  obtain ⟨k, hk⟩ := w926297 ()
  have w234825 : ∀ m : ℕ, Real.exp (((m : ℤ) : ℝ) * (Real.log (sig μ * s) + 3 * (i : ℝ) * Real.log L)) = s' ^ m := by
    intro m
    rw [Int.cast_natCast, Real.exp_nat_mul, w354342]
  have w467514 : (1 : ℝ) ≤ L ^ (3 * i) := one_le_pow₀ w831488.le
  have w783377 : 0 < s' := by positivity
  have w262634 : sig μ * s ≤ s' := by rw [hs']; nlinarith [mul_pos hσ hs]
  have w457049 : s' ≤ s / 2 := by
    have h1 : L ^ (3 * i) ≤ L ^ (3 * (μ + 1) ^ 2) := pow_le_pow_right₀ w831488.le (by omega)
    have h2 := w672926 μ
    rw [← hL] at h2
    rw [hs']
    nlinarith [mul_pos hσ hs]
  simp only [w234825] at hk
  set X := ‖w046811 (k : ℕ) f t‖ * s' ^ (k : ℕ) with w836095
  have hlt : ∀ l : Fin (μ + 1), l ≠ k → ‖w046811 (l : ℕ) f t‖ * s' ^ (l : ℕ) ≤ X / L := by
    intro l hl
    rw [le_div_iff₀ (by linarith)]
    linarith [hk l hl]
  have w264725 : ∀ l : Fin (μ + 1), ‖w046811 (l : ℕ) f t‖ * s' ^ (l : ℕ) ≤ X := by
    intro l
    by_cases hl : l = k
    · rw [hl]
    · have h1 := hk l hl
      have h2 : 0 ≤ ‖w046811 (l : ℕ) f t‖ * s' ^ (l : ℕ) := by positivity
      nlinarith
  have w437185 : 0 < X := by
    have h := w264725 ⟨w702372, by omega⟩
    have : 0 < ‖w046811 w702372 f t‖ * s' ^ w702372 := mul_pos (norm_pos_iff.mpr w191378) (pow_pos w783377 _)
    simp only at h
    linarith
  have w337904 : ∀ y : ℂ, ‖y - t‖ ≤ s' → ‖f y - w046811 (k : ℕ) f t * (y - t) ^ (k : ℕ)‖ ≤ 3 / 8 * X := by
    intro y hy
    have w751302 : ‖y - t‖ ≤ ρ / 2 := by nlinarith
    obtain ⟨l, hl, htail⟩ := w501297 μ κ ρ f t hρ w039027 y w751302
    have hsplit : f y - w046811 (k : ℕ) f t * (y - t) ^ (k : ℕ) =
        (f y - ∑ j ∈ Finset.range (μ + 1), w046811 j f t * (y - t) ^ j) +
          ∑ j ∈ Finset.univ.erase k, w046811 (j : ℕ) f t * (y - t) ^ (j : ℕ) := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), Finset.sum_range
        (fun j => w046811 j f t * (y - t) ^ j)]
      ring
    have hsum : ‖∑ j ∈ Finset.univ.erase k, w046811 (j : ℕ) f t * (y - t) ^ (j : ℕ)‖ ≤ X / 4 := by
      refine (norm_sum_le _ _).trans ?_
      have w220495 : ∀ j ∈ Finset.univ.erase k, ‖w046811 (j : ℕ) f t * (y - t) ^ (j : ℕ)‖ ≤ X / L := by
        intro j hj
        rw [norm_mul, norm_pow]
        have w931535 : ‖y - t‖ ^ (j : ℕ) ≤ s' ^ (j : ℕ) := pow_le_pow_left₀ (norm_nonneg _) hy _
        have := hlt j (Finset.ne_of_mem_erase hj)
        have : ‖w046811 (j : ℕ) f t‖ * ‖y - t‖ ^ (j : ℕ) ≤ ‖w046811 (j : ℕ) f t‖ * s' ^ (j : ℕ) :=
          mul_le_mul_of_nonneg_left w931535 (norm_nonneg _)
        linarith
      refine (Finset.sum_le_sum w220495).trans ?_
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.add_sub_cancel, mul_div_assoc',
        div_le_div_iff₀ (by linarith) (by norm_num)]
      rw [hL]
      nlinarith
    have w865978 : 2 * κ * (‖y - t‖ / ρ) * (‖w046811 l f t‖ * ‖y - t‖ ^ l) ≤ 1 / 16 * X := by
      have hc : 2 * κ * (‖y - t‖ / ρ) ≤ 1 / 16 := by
        rw [mul_div_assoc', div_le_iff₀ hρ]
        nlinarith
      have hb : ‖w046811 l f t‖ * ‖y - t‖ ^ l ≤ X := by
        have h := w264725 ⟨l, by omega⟩
        simp only at h
        have : ‖w046811 l f t‖ * ‖y - t‖ ^ l ≤ ‖w046811 l f t‖ * s' ^ l :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy _) (norm_nonneg _)
        linarith
      exact mul_le_mul hc hb (by positivity) (by norm_num)
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    linarith
  have hft : w046811 0 f t = f t := by simp [w046811]
  rcases Nat.eq_zero_or_pos (k : ℕ) with w532320 | w532320
  ·
    have hX : X = ‖f t‖ := by rw [w836095, w532320, pow_zero, mul_one, hft]
    have hzt : ‖z - t‖ ≤ s' := by
      rw [mem_ball, dist_eq_norm] at hz
      linarith
    have h := w337904 z hzt
    rw [w532320, pow_zero, mul_one, hft] at h
    have h2 := norm_sub_norm_le (f z) (f t)
    rw [hX] at h
    linarith
  ·
    exfalso
    have w703557 : f t ≠ 0 := hnz t (mem_ball_self hs)
    have w037248 : (⟨0, by omega⟩ : Fin (μ + 1)) ≠ k := by
      intro h
      rw [← h] at w532320
      simp at w532320
    have w740289 := hlt ⟨0, by omega⟩ w037248
    simp only [pow_zero, mul_one, hft] at w740289
    have w395151 : ‖f t‖ ≤ X / 4 := by
      refine w740289.trans ?_
      exact div_le_div_of_nonneg_left w437185.le (by norm_num) w229907
    have hs's : s' < s := by linarith
    have hball : ball t s ⊆ ball t (2 * ρ) := ball_subset_ball (by nlinarith)
    have w184692 : DifferentiableOn ℂ (fun y => (f y)⁻¹) (ball t s) :=
      (hdiff.mono hball).inv (fun y hy => hnz y hy)
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball t s') isBounded_ball
      (w184692.diffContOnCl_ball (closedBall_subset_ball hs's)) (C := (5 / 8 * X)⁻¹) (z := t) ?_
      (by rw [closure_ball _ w783377.ne']; exact mem_closedBall_self w783377.le)
    · rw [norm_inv, inv_le_inv₀ (norm_pos_iff.mpr w703557) (by positivity)] at hmax
      linarith
    · rw [frontier_ball _ w783377.ne']
      intro y hy
      rw [mem_sphere, dist_eq_norm] at hy
      have h := w337904 y hy.le
      have hak : ‖w046811 (k : ℕ) f t * (y - t) ^ (k : ℕ)‖ = X := by
        rw [norm_mul, norm_pow, hy]
      have h2 := norm_sub_norm_le (w046811 (k : ℕ) f t * (y - t) ^ (k : ℕ)) (f y)
      rw [norm_sub_rev, hak] at h2
      have hfy : 5 / 8 * X ≤ ‖f y‖ := by linarith
      rw [norm_inv]
      exact inv_anti₀ (by positivity) hfy

theorem w701404 : w029086 := w494923 w746650 w620418

end w099071.A
