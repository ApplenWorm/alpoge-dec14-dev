module

public import P.M47483
public import P.M71103

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
namespace w357961.w080701.w936444
open w903466

variable {L : Type*} [w694147 L] {x z : w560912 L} {R ϑ : ℝ} {r : ℕ}

theorem w624076 (hR : 0 ≤ R) : w032032 (0 : w560912 L) R :=
  ⟨w560912.w747297 (neg_nonpos.2 hR), fun _ ha => w560912.w185575 (hR.trans_lt ha)⟩

theorem w152656 (hL : v296260 L = 1) (hR : 0 ≤ R) (hx : w032032 x R) : w225675 x ≤ R := by
  have := w560912.w757145 hx.1 hx.2
  rw [hL, mul_one] at this
  exact (abs_le_of_sq_le_sq' this hR).2

theorem w345654 (hL : v296260 L = 1) (S : L) : w225675 (w560912.v777704 S) ≤ 1 := by
  have := w560912.w021539 S
  rw [hL, ← w560912.w626534, ← one_pow 2] at this
  exact (abs_le_of_sq_le_sq' this zero_le_one).2

theorem w188553 (hL : v296260 L = 1) (S : L) (x : w560912 L) : |w530770 (w560912.v777704 S) x| ≤ w225675 x :=
  (w248048 _ _).trans (mul_le_of_le_one_left (w603083 x) (w345654 hL S))

theorem w491130 (hL : v296260 L = 1) (x : w560912 L) : |x.v463997| ≤ w225675 x := by
  simpa [w560912.w226703, w560912.w120078] using w188553 hL ⊤ x

theorem w880064 (w370961 : 0 < ϑ) (hz : w322661 z ϑ (r * ϑ)) (u : w560912 L) :
    w530770 z u = -(r * ϑ) * u.v463997 + ϑ * ∑ v : Fin (2 * r), w530770 (w560912.v777704 (z.step (((v : ℕ) + 1 - r) * ϑ))) u := by
  have w497879 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := 2 * r)
    (a := fun k : ℕ => ((k : ℝ) - r) * ϑ) fun k _ => w560912.w864124 z u _ _
  have w189907 : ∀ k : ℕ, ∫ a in ((k : ℝ) - r) * ϑ..(((k + 1 : ℕ) : ℝ) - r) * ϑ, w530770 (w560912.v777704 (z.step a)) u =
      ϑ * w530770 (w560912.v777704 (z.step (((k : ℝ) + 1 - r) * ϑ))) u := fun k => by
    have le : ((k : ℝ) - r) * ϑ ≤ (((k + 1 : ℕ) : ℝ) - r) * ϑ := by push_cast; nlinarith
    rw [intervalIntegral.integral_congr_ae (g := fun _ => w530770 (w560912.v777704 (z.step (((k : ℝ) + 1 - r) * ϑ))) u)
      (ae_of_all _ fun a ha => ?_), intervalIntegral.integral_const, smul_eq_mul]
    · push_cast; ring
    rw [Set.uIoc_of_le le] at ha
    have ceil : ⌈a / ϑ⌉ = (k : ℤ) + 1 - r := by
      rw [Int.ceil_eq_iff, lt_div_iff₀ w370961, div_le_iff₀ w370961]
      push_cast at ha ⊢
      exact ⟨by linarith [ha.1], ha.2⟩
    rw [hz.1 a, ceil, mul_comm]
    push_cast
    rfl
  rw [w560912.w727992 (by positivity) hz.2.1 hz.2.2, Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k : ℕ => ϑ * w530770 (w560912.v777704 (z.step (((k : ℝ) + 1 - r) * ϑ))) u),
    ← Finset.sum_congr rfl fun k _ => w189907 k, w497879]
  congr 2 <;> push_cast <;> ring

theorem w433358 (w370961 : 0 < ϑ) (hz : w032032 z R) (hr : R ≤ r * ϑ) : w322661 (z.v189190 ϑ 0 w370961) ϑ (r * ϑ) := by
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · simp [mul_div_cancel_left₀ _ w370961.ne']
  · have : -(r * ϑ) / ϑ = ((-r : ℤ) : ℝ) := by push_cast; field_simp
    rw [w560912.w722726, sub_zero, this, Int.ceil_intCast, eq_top_iff, ← hz.1]
    exact z.anti (by push_cast; linarith)
  · refine hz.2 _ ?_
    have := Int.le_ceil (a / ϑ)
    rw [div_le_iff₀ w370961] at this
    rw [sub_zero]
    linarith

end w357961.w080701.w936444
