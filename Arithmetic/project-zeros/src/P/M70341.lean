module

public import P.M03453
public import P.M97304
public import P.M26152
public import P.M85479

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w153456

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

private theorem w600876 {w : w883580.w178017} {Γ : Type} [Fintype Γ] [Nonempty Γ] {y : w889322 w Γ}
    {R D o : ℝ} (h : v542217 y R D o) : 0 ≤ R ∧ 0 ≤ o := by
  obtain ⟨E, J, -, hE, -⟩ := w357961.w080701.w945056 Γ ∅
  obtain ⟨x, hx, hd⟩ := h E hE
  exact ⟨w357961.w080701.v155653.IsRat.w046131 hx, le_trans dist_nonneg hd⟩

private theorem w874592 {S S₁ δ : ℝ} (hr : v477383.w142918 S S₁ δ) : S₁ ^ 7 * Real.log S ≤ 8 * S := by
  have hS : 0 < S := by linarith [hr.w414919]
  have hS₁ : 0 ≤ S₁ := by linarith [hr.w890057]
  have w764235 : Real.exp (Real.log S / 8) ^ 8 = S := by
    rw [← Real.exp_nat_mul]
    push_cast
    rw [show (8 : ℝ) * (Real.log S / 8) = Real.log S by ring, Real.exp_log hS]
  have w846707 : 0 ≤ Real.exp (Real.log S / 8) := (Real.exp_pos _).le
  have w463900 : Real.log S ≤ 8 * Real.exp (Real.log S / 8) := by
    have := Real.add_one_le_exp (Real.log S / 8)
    linarith
  have w684744 : S₁ ≤ Real.exp (Real.log S / 8) := by
    have w376869 : S₁ ^ 8 ≤ Real.exp (Real.log S / 8) ^ 8 := by rw [w764235]; exact hr.w252365
    exact (pow_le_pow_iff_left₀ hS₁ w846707 (by norm_num)).1 w376869
  have w823810 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.w414919])
  calc S₁ ^ 7 * Real.log S ≤ Real.exp (Real.log S / 8) ^ 7 * (8 * Real.exp (Real.log S / 8)) :=
        mul_le_mul (pow_le_pow_left₀ hS₁ w684744 7) w463900 w823810 (by positivity)
    _ = 8 * Real.exp (Real.log S / 8) ^ 8 := by ring
    _ = 8 * S := by rw [w764235]

private theorem w806376 {S S₁ δ : ℝ} (hr : v477383.w142918 S S₁ δ) : 1 ≤ Real.log S₁ := by
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.w890057
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

private theorem w809944 (β : ℝ) (r : ℕ) : ∑ l, (w398373 β r l : ℝ) ≤ (w021946 β r : ℝ) + 1 := by
  have h1 : ∀ l : Fin (w021946 β r + 1), (w398373 β r l : ℝ) ≤ 1 := by
    intro l
    unfold w398373
    rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
    rcases (Nat.cast_nonneg (w288658 β r) : (0 : ℝ) ≤ _).eq_or_lt with h | h
    · rw [← h, div_zero]; norm_num
    · rw [div_le_one h]
      have : w021946 β r - (l : ℕ) + r ≤ w288658 β r := by unfold w288658; omega
      exact_mod_cast this
  calc ∑ l, (w398373 β r l : ℝ) ≤ ∑ _l : Fin (w021946 β r + 1), (1 : ℝ) := Finset.sum_le_sum fun l _ => h1 l
    _ = (w021946 β r : ℝ) + 1 := by simp


private theorem w581291 {ρ r' R s L δ S₁ w097933 W w922546 w675108 σ ℓ o w114542 : ℝ} (w337119 : 2 ≤ ρ) (w216286 : r' + 2 ≤ ρ)
    (w424520 : 0 ≤ r') (w221876 : 0 ≤ R) (hs1 : 1 ≤ s) (w831488 : 1 ≤ L) (w522544 : 0 < δ) (hδ1 : δ ≤ 1) (hSR : 0 ≤ w097933)
    (w547309 : 0 ≤ W) (hK : S₁ * W ≤ 8 * w097933) (w523603 : 0 ≤ w922546) (w429428 : w922546 ≤ r' + 1) (w773883 : 0 ≤ w675108)
    (w238492 : ρ * (r' + 1) ^ 2 * w675108 ≤ w097933 / 10 ^ 10) (hC : 10 ^ 12 * ρ * (R + 1 + s * L) * (r' + 1) ≤ S₁)
    (hσ : σ ≤ (r' + 1) * s) (hσ1 : 1 ≤ σ) (hℓ : ℓ ≤ 3 * L) (w122429 : 0 ≤ ℓ) (ho : 0 ≤ o) (hsN : 0 ≤ w114542) :
    (r' + 1) * (R + 1) ≤ S₁ ∧ (r' + 1) * w675108 + (r' + 1) * W ≤ w097933 ∧ σ ≤ S₁ ∧ ρ ≤ S₁ ∧
    (r' + 1) * (R + δ) ≤ S₁ ∧ w922546 * w675108 + (r' + 1) * W ≤ w097933 / 10 ^ 9 ∧
    ρ * ((r' + 1) * (R + δ)) + δ + 20 * (ρ + 1) * σ * ℓ + r' + 2 ≤ S₁ ∧
    ρ * (w922546 * w675108 + (r' + 1) * W) + W + (r' + 2) * W ≤ w097933 / 10 ^ 9 ∧
    ρ * ((r' + 1) * (R + δ)) + δ + 20 * (ρ + 1) * σ * ℓ + r' + 2 ≤
      ρ * (10 ^ 12 * (R + 1 + s * L) * (r' + 1) - δ) ∧
    ρ * (w922546 * w675108 + (r' + 1) * W) + W + (r' + 2) * W ≤ ρ * (w097933 / 10 ^ 8 - W) ∧
    ρ * (w114542 * o + δ) + δ + (2 * ρ + r' + 3) * δ ≤ ρ * (10 ^ 12 * (w114542 * o + δ) - δ) := by
  have hN1 : 1 ≤ r' + 1 := by linarith
  have hsL : 1 ≤ s * L := by nlinarith only [hs1, w831488]
  have hA1 : 1 ≤ R + 1 + s * L := by linarith
  have w821099 : 2 ≤ ρ * (r' + 1) := by nlinarith only [w337119, hN1]
  have hB : 1 ≤ (r' + 1) * (R + 1 + s * L) := by nlinarith only [hN1, hA1]
  have w982678 : 10 ^ 12 * (ρ * ((r' + 1) * (R + 1 + s * L))) ≤ S₁ := by linarith only [hC]
  have w759598 : 2 ≤ ρ * ((r' + 1) * (R + 1 + s * L)) := by nlinarith only [w337119, hB]
  have hP : 10 ^ 12 * (ρ * (r' + 1)) ≤ S₁ := by
    nlinarith only [w982678, mul_le_mul_of_nonneg_left hA1 (by linarith : (0 : ℝ) ≤ ρ * (r' + 1))]
  have w755951 : ρ * (r' + 1) * W ≤ 8 * w097933 / 10 ^ 12 := by
    nlinarith only [mul_le_mul_of_nonneg_right hP w547309, hK]
  have w493987 : (r' + 1) * W ≤ 8 * w097933 / 10 ^ 12 := by
    nlinarith only [w755951, mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ρ - 1) (by linarith : (0 : ℝ) ≤ r' + 1)) w547309]
  have w418956 : W ≤ 8 * w097933 / 10 ^ 12 := by nlinarith only [w493987, mul_nonneg w424520 w547309]
  have w705866 : ρ * (w922546 * w675108) ≤ w097933 / 10 ^ 10 := by
    have h1 : 0 ≤ (r' + 1) ^ 2 - w922546 := by nlinarith only [w429428, hN1]
    nlinarith only [w238492, mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ρ) h1) w773883]
  have w943187 : w922546 * w675108 ≤ w097933 / 10 ^ 10 := by
    nlinarith only [w705866, mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ρ - 1) w523603) w773883]
  have w801166 : (r' + 1) * w675108 ≤ w097933 / 10 ^ 10 := by
    have h1 : 0 ≤ ρ * (r' + 1) ^ 2 - (r' + 1) := by nlinarith only [w821099, hN1]
    nlinarith only [w238492, mul_nonneg h1 w773883]
  have w751008 : (r' + 1) * (R + 1) ≤ ρ * ((r' + 1) * (R + 1 + s * L)) := by
    nlinarith only [w759598, mul_nonneg (by linarith : (0 : ℝ) ≤ ρ - 1) (by linarith : (0 : ℝ) ≤ (r' + 1) * (R + 1 + s * L)),
      mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ s * L)]
  have w607306 : σ * ℓ ≤ (r' + 1) * s * (3 * L) :=
    mul_le_mul hσ hℓ w122429 (by nlinarith only [hN1, hs1])
  have w954427 : 0 ≤ σ * ℓ := mul_nonneg (by linarith) w122429
  have w961776 : (ρ + 1) * (σ * ℓ) ≤ 2 * ρ * ((r' + 1) * s * (3 * L)) := by
    nlinarith only [w607306, w954427, w337119, mul_le_mul_of_nonneg_left w607306 (by linarith : (0 : ℝ) ≤ 2 * ρ)]
  have w247527 : ρ * ((r' + 1) * (R + δ)) ≤ ρ * ((r' + 1) * (R + 1)) := by
    have : (r' + 1) * (R + δ) ≤ (r' + 1) * (R + 1) := by nlinarith only [hN1, hδ1]
    exact mul_le_mul_of_nonneg_left this (by linarith)
  have w740289 : δ + r' + 2 ≤ 2 * (ρ * (r' + 1)) := by nlinarith only [hδ1, w216286, w337119, hN1]
  have w619423 : ρ * ((r' + 1) * (R + δ)) + δ + 20 * (ρ + 1) * σ * ℓ + r' + 2 ≤
      122 * (ρ * ((r' + 1) * (R + 1 + s * L))) := by
    have e1 : 20 * (ρ + 1) * σ * ℓ = 20 * ((ρ + 1) * (σ * ℓ)) := by ring
    have e2 : ρ * ((r' + 1) * (R + 1 + s * L)) = ρ * ((r' + 1) * (R + 1)) + ρ * ((r' + 1) * s * L) := by ring
    have w694113 : 2 * ρ * ((r' + 1) * s * (3 * L)) = 6 * (ρ * ((r' + 1) * s * L)) := by ring
    have h4 : ρ * (r' + 1) ≤ ρ * ((r' + 1) * (R + 1 + s * L)) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA1 (by linarith : (0 : ℝ) ≤ r' + 1))
        (by linarith : (0 : ℝ) ≤ ρ)
      linarith only [this]
    have h5 : 0 ≤ ρ * ((r' + 1) * (R + 1)) := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ R + 1)
      exact mul_nonneg (by linarith) this
    have w911673 : 0 ≤ ρ * ((r' + 1) * s * L) := by
      have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ s)) (by linarith : (0 : ℝ) ≤ L)
      exact mul_nonneg (by linarith) this
    linarith only [e1, e2, w694113, w961776, w247527, w740289, h4, h5, w911673]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [w751008, w982678, w759598]
  · linarith only [w801166, w493987, hSR]
  · have : (r' + 1) * s ≤ ρ * ((r' + 1) * (R + 1 + s * L)) := by
      have h1 : (r' + 1) * s ≤ (r' + 1) * (R + 1 + s * L) := by
        nlinarith only [mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ R + 1),
          mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ s)) (by linarith : (0 : ℝ) ≤ L - 1)]
      nlinarith only [h1, mul_nonneg (by linarith : (0 : ℝ) ≤ ρ - 1) (by linarith : (0 : ℝ) ≤ (r' + 1) * (R + 1 + s * L))]
    linarith only [this, hσ, w982678, w759598]
  · nlinarith only [hP, w337119, hN1, mul_nonneg (by linarith : (0 : ℝ) ≤ ρ) w424520]
  · have : (r' + 1) * (R + δ) ≤ (r' + 1) * (R + 1) := by nlinarith only [hN1, hδ1]
    linarith only [this, w751008, w982678, w759598]
  · linarith only [w943187, w493987, hSR]
  · linarith only [w619423, w982678, w759598]
  · have h1 : (r' + 3) * W ≤ 2 * (ρ * (r' + 1) * W) := by
      nlinarith only [mul_nonneg (by nlinarith only [w216286, w337119, hN1] : (0 : ℝ) ≤ 2 * (ρ * (r' + 1)) - (r' + 3)) w547309]
    have e : ρ * (w922546 * w675108 + (r' + 1) * W) = ρ * (w922546 * w675108) + ρ * (r' + 1) * W := by ring
    nlinarith only [h1, e, w705866, w755951, hSR]
  · have h1 : 0 ≤ ρ * ((10 ^ 12 - 122) * ((r' + 1) * (R + 1 + s * L)) - δ) := by
      apply mul_nonneg (by linarith)
      nlinarith only [hB, hδ1]
    nlinarith only [w619423, h1]
  · have h1 : (r' + 3) * W ≤ 2 * (ρ * (r' + 1) * W) := by
      nlinarith only [mul_nonneg (by nlinarith only [w216286, w337119, hN1] : (0 : ℝ) ≤ 2 * (ρ * (r' + 1)) - (r' + 3)) w547309]
    have e : ρ * (w922546 * w675108 + (r' + 1) * W) = ρ * (w922546 * w675108) + ρ * (r' + 1) * W := by ring
    have h2 : 0 ≤ (ρ - 1) * (w097933 / 10 ^ 8 - W) := mul_nonneg (by linarith) (by linarith only [w418956, hSR])
    nlinarith only [h1, e, w705866, w755951, hSR, h2, w418956]
  · have h1 : 0 ≤ ρ * (w114542 * o) := mul_nonneg (by linarith) (mul_nonneg hsN ho)
    have h2 : 0 ≤ ρ * δ := mul_nonneg (by linarith) w522544.le
    have h3 : 0 ≤ (2 * ρ - r' - 4) * δ := mul_nonneg (by linarith) w522544.le
    nlinarith only [h1, h2, h3]

private theorem w824183 {w : w883580.w178017} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {h η β : ℝ} {r : ℕ} {k₀ : ℤ} {q q' : ℕ} [NeZero q] [NeZero q']
    (y : w889322 w (w502244.Box fun _ : Φ × Fin (r + 1) => q)) {R D o w097933 S₁ w480636 z : ℝ}
    (hnum : v037641 h η β r k₀) (hr : v477383.w142918 w097933 S₁ w480636) (hy : v542217 y R D o)
    (hq : Real.log q ≤ z) (hz : 1 ≤ z)
    (hC : (10 : ℝ) ^ 12 * (w288658 β r : ℝ) *
      (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁) * ((w021946 β r : ℝ) + 1) ≤ S₁)
    (hD : (w288658 β r : ℝ) * ((w021946 β r : ℝ) + 1) ^ 2 * D ≤ w097933 / 10 ^ 10) (i : Fin 3) :
    v542217 (w803705 (β := β) (some (w592841 i)) q' (v640107 (β := β) y))
      ((10 : ℝ) ^ 12 * (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁) *
        ((w021946 β r : ℝ) + 1))
      (w097933 / 10 ^ 8) ((10 : ℝ) ^ 12 * (Real.sqrt ((w021946 β r : ℝ) + 1) * o + w480636)) := by
  obtain ⟨w221876, w116903⟩ := w600876 hy
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hnum.w879364
  have w767815 : (w288658 β r : ℝ) = (w021946 β r : ℝ) + 2 * r := by simp [w288658]
  have w424520 : (0 : ℝ) ≤ w021946 β r := Nat.cast_nonneg _
  have w337119 : (2 : ℝ) ≤ w288658 β r := by rw [w767815]; linarith
  have w401770 : (0 : ℝ) < w288658 β r := by linarith
  have w216286 : (w021946 β r : ℝ) + 2 ≤ w288658 β r := by rw [w767815]; linarith
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.w890057
  have w807230 : (0 : ℝ) < S₁ := by linarith
  have w522544 : 0 < w480636 := lt_of_lt_of_le (by positivity) hr.w458423
  have hδ1 : w480636 ≤ 1 := hr.w922889
  have w831488 : 1 ≤ Real.log S₁ := w806376 hr
  have hSR : 0 ≤ w097933 := by linarith [hr.w414919]
  have w547309 : 0 ≤ S₁ ^ 6 * Real.log w097933 := mul_nonneg (by positivity) (Real.log_nonneg (by linarith [hr.w414919]))
  have hK : S₁ * (S₁ ^ 6 * Real.log w097933) ≤ 8 * w097933 := by
    have := w874592 hr
    calc S₁ * (S₁ ^ 6 * Real.log w097933) = S₁ ^ 7 * Real.log w097933 := by ring
      _ ≤ 8 * w097933 := this
  have w229801 : (0 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z := by positivity
  have hs1 : 1 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1 by linarith)
    rwa [Real.sqrt_one] at this
  have w344415 : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) ^ 2 =
      (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1 := Real.sq_sqrt (by linarith)
  have hy' : v542217 y R (max D 0) o := w975957 hy le_rfl (le_max_left D 0) le_rfl
  have w773883 : 0 ≤ max D 0 := le_max_right D 0
  have w238492 : (w288658 β r : ℝ) * ((w021946 β r : ℝ) + 1) ^ 2 * max D 0 ≤ w097933 / 10 ^ 10 := by
    rcases le_total D 0 with hD0 | hD0
    · rw [max_eq_right hD0, mul_zero]; positivity
    · rw [max_eq_left hD0]; exact hD
  have w429428 : ∑ l, (w398373 β r l : ℝ) ≤ (w021946 β r : ℝ) + 1 := w809944 β r
  have w523603 : 0 ≤ ∑ l, (w398373 β r l : ℝ) := Finset.sum_nonneg fun l _ => (w398373 β r l).2
  have hσ2 : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((w021946 β r : ℝ) + 1) * z + 1) ^ 2 =
      (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((w021946 β r : ℝ) + 1) * z + 1 := Real.sq_sqrt (by positivity)
  have hσ1 : 1 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((w021946 β r : ℝ) + 1) * z + 1) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((w021946 β r : ℝ) + 1) * z + 1 by
      nlinarith only [w229801, mul_nonneg w229801 w424520])
    rwa [Real.sqrt_one] at this
  have w040943 : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((w021946 β r : ℝ) + 1) * z + 1) ≤
      ((w021946 β r : ℝ) + 1) * Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) := by
    have h0 : 0 ≤ ((w021946 β r : ℝ) + 1) * Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) := by positivity
    rw [← Real.sqrt_sq h0]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, w344415]
    nlinarith only [mul_nonneg (mul_nonneg w424520 (by linarith : (0 : ℝ) ≤ (w021946 β r : ℝ) + 1)) w229801, w424520]
  have hH : Real.log (∏ _α : w386538 Φ β r, (q : ℝ)) ≤
      Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((w021946 β r : ℝ) + 1) * z + 1) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hσ2]
    have hcard : ((Fintype.card (w386538 Φ β r) : ℕ) : ℝ) =
        (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((w021946 β r : ℝ) + 1) := by
      simp [w386538, Fintype.card_prod]
    rw [hcard]
    have := mul_le_mul_of_nonneg_left hq
      (by positivity : (0 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((w021946 β r : ℝ) + 1))
    linarith

  have hsN : 0 ≤ Real.sqrt ((w021946 β r : ℝ) + 1) := Real.sqrt_nonneg _
  obtain ⟨-, -, w413779, -, -, -, -, -, -, -, -⟩ := w581291 (ℓ := 0) (o := o) w337119 w216286 w424520 w221876 hs1 w831488 w522544
    hδ1 hSR w547309 hK w523603 w429428 w773883 w238492 hC w040943 hσ1 (by linarith) le_rfl w116903 hsN
  have hℓ : 1 + Real.log (Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((w021946 β r : ℝ) + 1) * z + 1) / w480636) ≤
      3 * Real.log S₁ := by
    have h1 : 1 / w480636 ≤ S₁ := (one_div_le w807230 w522544).mp hr.w458423
    have h2 : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((w021946 β r : ℝ) + 1) * z + 1) / w480636 ≤ S₁ * S₁ := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul w413779 h1 (by positivity) w807230.le
    have h3 := Real.log_le_log (div_pos (by linarith) w522544) h2
    rw [Real.log_mul w807230.ne' w807230.ne'] at h3
    linarith
  have w122429 : 0 ≤ 1 + Real.log (Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((w021946 β r : ℝ) + 1) * z + 1) / w480636) := by
    have := Real.log_nonneg ((one_le_div w522544).mpr (le_trans hδ1 hσ1))
    linarith
  obtain ⟨c1, c2, -, w905775, w383179, w550517, w548892, w421463, w858088, w564439, w670335⟩ := w581291 (o := o) w337119 w216286 w424520 w221876 hs1 w831488 w522544
    hδ1 hSR w547309 hK w523603 w429428 w773883 w238492 hC w040943 hσ1 hℓ w122429 w116903 hsN
  have hw := w920300.v468098.w609563.w732161 (β := β) hr (by linarith only [c1]) (by linarith only [c2]) hy'
  have h1 := w949402 hr (w288658 β r : ℝ≥0) (by rw [NNReal.coe_natCast]; exact w905775) (by linarith only [w383179])
    (by linarith only [w550517]) hw
  simp only [NNReal.coe_natCast] at h1
  have h2 := w920300.v173046.w080899 (q' := fun _ : w386538 Φ β r => q') hr (some (w592841 i)) (2 * r : ℝ≥0)
    (by push_cast; linarith only [w905775, w767815]) hσ1 w413779 (by simpa using hH)
    (by push_cast; rw [← w767815]; linarith only [w548892]) (by linarith only [w421463]) h1
  push_cast at h2
  rw [← w767815] at h2
  have h3 := w949402 hr ((w288658 β r : ℝ≥0)⁻¹) (by
      rw [NNReal.coe_inv, NNReal.coe_natCast]
      have : ((w288658 β r : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith) (by linarith only [w548892]) (by linarith only [w421463]) h2
  rw [NNReal.coe_inv, NNReal.coe_natCast] at h3
  refine w975957 h3 ?_ ?_ ?_
  · have := (inv_mul_le_iff₀ w401770).2 w858088
    linarith
  · have := (inv_mul_le_iff₀ w401770).2 w564439
    linarith
  · have := (inv_mul_le_iff₀ w401770).2 w670335
    linarith

theorem w711591 : ∃ C : ℝ, 0 < C ∧ ∀ {w : w883580.w178017} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {h η β : ℝ} {r : ℕ} {k₀ : ℤ}
    {q q' : ℕ} [NeZero q] [NeZero q'] (y : w889322 w (w502244.Box fun _ : Φ × Fin (r + 1) => q))
    {R D o w097933 S₁ w480636 z : ℝ}, v037641 h η β r k₀ → v477383.w142918 w097933 S₁ w480636 → v542217 y R D o →
    Real.log q ≤ z → 1 ≤ z →
    C * w288658 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (w021946 β r + 1) ≤ S₁ →
    w288658 β r * (w021946 β r + 1) ^ 2 * D ≤ w097933 / 10 ^ 10 → ∀ i : Fin 3,
    v542217 (w803705 (β := β) (some (w592841 i)) q' (v640107 (β := β) y))
      (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (w021946 β r + 1))
      (w097933 / 10 ^ 8) (C * (Real.sqrt (w021946 β r + 1) * o + w480636)) := by
  refine ⟨10 ^ 12, by norm_num, ?_⟩
  intro w Φ _ _ h η β r k₀ q q' _ _ y R D o w097933 S₁ w480636 z hnum hr hy hq hz hC hD i
  exact w824183 y hnum hr hy hq hz hC hD i

end w920300.v468098.w153456
