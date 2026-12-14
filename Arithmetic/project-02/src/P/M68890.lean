import P.M69287

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

namespace w163870

theorem w375820 {F : Type} [Field F] (A : Subalgebra F F⸨X⸩) : v973109 A F = A := by
  have h : (fun y : F⸨X⸩ => y.map (algebraMap F F)) = id := by
    funext y
    ext n
    rfl
  simp only [v973109, h, Set.image_id]
  exact Algebra.adjoin_eq A

theorem w911182 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v x) +
      ∑ᶠ v : FinitePlace F, Real.log (v x) = 0 := by
  have h := NumberField.prod_abs_eq_one hx
  have h1 := left_ne_zero_of_mul_eq_one h
  have h2 := right_ne_zero_of_mul_eq_one h
  have hl := congrArg Real.log h
  rw [Real.log_mul h1 h2, Real.log_one,
    Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx).ne'),
    Real.log_finprod (fun w => FinitePlace.pos_iff.mpr hx)] at hl
  simpa only [Real.log_pow] using hl

theorem w694172 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    {v : FinitePlace F | v x ≠ 1}.Finite :=
  FinitePlace.hasFiniteMulSupport hx

theorem w698495 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    (Function.support fun v : FinitePlace F => Real.log (v x)).Finite := by
  refine (w694172 hx).subset fun v w573381 => ?_
  intro h1
  have h2 := Function.mem_support.mp w573381
  simp only [h1, Real.log_one] at h2
  exact h2 rfl

theorem w273557 {F : Type} [Field F] [NumberField F] (c : F) :
    (Function.support fun v : FinitePlace F => log⁺ (v c)).Finite := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  refine (w694172 hc).subset fun v w573381 => ?_
  intro h1
  have h2 := Function.mem_support.mp w573381
  simp only [h1, Real.posLog_one] at h2
  exact h2 rfl

end w163870

theorem w163870 : w531949 := by
  intro _ F _ _ A η θ θ' b c R h hb hR hη hθ w425588 h0 w918091 hint hle
  classical
  rw [w163870.w375820] at hle
  have hR' : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR
  have hRb : (R : F) / b ≠ 0 := div_ne_zero hR' hb
  let w868768 : FinitePlace F → F⸨X⸩ := fun v => if 1 ≤ v c then θ' else θ
  have hcoeff : ∀ v, (w868768 v).coeff 0 = if 1 ≤ v c then (R : F) * c / b else (R : F) / b := by
    intro v
    by_cases w573381 : 1 ≤ v c
    · simp only [w868768, ite_eq_left w573381, w918091]
    · simp only [w868768, ite_eq_right w573381, h0]
  have w357615 : ∀ v : FinitePlace F, 1 ≤ v c → c ≠ 0 := by
    intro v w573381 hc
    rw [hc, map_zero] at w573381
    linarith
  have w167635 : ∀ v : FinitePlace F, Real.log (v ((w868768 v).coeff 0)) =
      Real.log (v ((R : F) / b)) + log⁺ (v c) := by
    intro v
    rw [hcoeff v]
    by_cases w573381 : 1 ≤ v c
    · have hc := w357615 v w573381
      rw [ite_eq_left w573381, mul_div_right_comm, map_mul,
        Real.log_mul (FinitePlace.pos_iff.mpr hRb).ne' (FinitePlace.pos_iff.mpr hc).ne',
        Real.posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact w573381)]
    · rw [ite_eq_right w573381, (Real.posLog_eq_zero_iff _).mpr
        (by rw [abs_of_nonneg (by positivity)]; exact (not_le.mp w573381).le), add_zero]
  have key := hle η w868768 hη ?_ ?_
  rotate_left
  · intro v
    by_cases w573381 : 1 ≤ v c
    · refine ⟨by simpa only [w868768, ite_eq_left w573381] using w425588, ?_,
        by simpa only [w868768, ite_eq_left w573381] using (hint v).2⟩
      rw [hcoeff v, ite_eq_left w573381]
      exact div_ne_zero (mul_ne_zero hR' (w357615 v w573381)) hb
    · refine ⟨by simpa only [w868768, ite_eq_right w573381] using hθ, ?_,
        by simpa only [w868768, ite_eq_right w573381] using (hint v).1 (not_le.mp w573381)⟩
      rw [hcoeff v, ite_eq_right w573381]
      exact hRb
  · rcases eq_or_ne c 0 with hc | hc
    · refine (w163870.w694172 hRb).subset fun v w573381 => ?_
      have hv' : ¬ 1 ≤ v c := by rw [hc, map_zero]; norm_num
      intro h1
      apply w573381
      rw [hcoeff v, ite_eq_right hv']
      exact h1
    · refine ((w163870.w694172 hRb).union (w163870.w694172 hc)).subset
        fun v w573381 => ?_
      by_contra hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
      apply w573381
      rw [hcoeff v, ite_eq_left hn.2.ge, mul_div_right_comm, map_mul, hn.1, hn.2, one_mul]
  have hfin : ∑ᶠ v : FinitePlace F, Real.log (v ((w868768 v).coeff 0)) =
      ∑ᶠ v : FinitePlace F, Real.log (v ((R : F) / b)) + ∑ᶠ v : FinitePlace F, log⁺ (v c) := by
    rw [finsum_congr w167635, finsum_add_distrib (w163870.w698495 hRb)
      (w163870.w273557 c)]
  have hinf : ∑ v : InfinitePlace F,
      (v.mult : ℝ) * (Real.log (v ((η v).coeff 0 * b)) - log⁺ (v c)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ((η v).coeff 0)) +
        ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v b) -
          ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v c) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, Real.log_mul (InfinitePlace.pos_iff.mpr (hη v).2.1).ne'
      (InfinitePlace.pos_iff.mpr hb).ne']
    ring
  have w164765 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ((R : F) / b)) =
      finrank ℚ F * Real.log R - ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v b) := by
    have w573381 : ∀ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ((R : F) / b)) =
        (v.mult : ℝ) * Real.log R - (v.mult : ℝ) * Real.log (v b) := by
      intro v
      rw [map_div₀, InfinitePlace.map_natCast,
        Real.log_div (Nat.cast_ne_zero.mpr hR) (InfinitePlace.pos_iff.mpr hb).ne']
      ring
    rw [Finset.sum_congr rfl fun v _ => w573381 v, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have w808828 := w163870.w911182 hRb
  rw [NumberField.logHeight₁_eq c, hinf]
  linarith [key, hfin, w164765, w808828]

end w439130.w705092.w113691
