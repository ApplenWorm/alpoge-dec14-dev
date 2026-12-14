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
  ⟨by rw [w560912.w767154]; exact ite_eq_left (by linarith),
    fun a ha => by rw [w560912.w767154]; exact ite_eq_right (not_le.2 (by linarith))⟩

theorem w152656 (hL : v296260 L = 1) (hR : 0 ≤ R) (hx : w032032 x R) : w225675 x ≤ R := by
  have h := w560912.w757145 hx.1 hx.2
  rw [hL, mul_one] at h
  nlinarith [w603083 x]

theorem w345654 (hL : v296260 L = 1) (S : L) : w225675 (w560912.v777704 S) ≤ 1 := by
  nlinarith [w560912.w626534 S, w694147.w021539 S, w603083 (w560912.v777704 S)]

theorem w188553 (hL : v296260 L = 1) (S : L) (x : w560912 L) : |w530770 (w560912.v777704 S) x| ≤ w225675 x :=
  (w248048 _ _).trans (mul_le_of_le_one_left (w603083 x) (w345654 hL S))

theorem w491130 (hL : v296260 L = 1) (x : w560912 L) : |x.v463997| ≤ w225675 x := by
  have h := w188553 hL ⊤ x
  rwa [w560912.w226703, w560912.w120078, one_mul] at h

theorem w880064 (w370961 : 0 < ϑ) (hz : w322661 z ϑ (r * ϑ)) (u : w560912 L) :
    w530770 z u = -(r * ϑ) * u.v463997
      + ϑ * ∑ v : Fin (2 * r), w530770 (w560912.v777704 (z.step (((v : ℕ) + 1 - r) * ϑ))) u := by
  obtain ⟨hm, h₁, h₂⟩ := hz
  rw [w560912.w727992 (by positivity) h₁ h₂ u]
  congr 1
  have w189907 (k : ℕ) : ∫ a in ((k : ℝ) - r) * ϑ..((k : ℝ) + 1 - r) * ϑ, w530770 (w560912.v777704 (z.step a)) u
      = ϑ * w530770 (w560912.v777704 (z.step (((k : ℝ) + 1 - r) * ϑ))) u := by
    rw [intervalIntegral.integral_congr_ae
      (g := fun _ => w530770 (w560912.v777704 (z.step (((k : ℝ) + 1 - r) * ϑ))) u),
      intervalIntegral.integral_const, smul_eq_mul]
    · ring
    refine Filter.Eventually.of_forall fun a ha => ?_
    rw [Set.uIoc_of_le (by linarith)] at ha
    have hc : ⌈a / ϑ⌉ = (k : ℤ) + 1 - r := by
      rw [Int.ceil_eq_iff, lt_div_iff₀ w370961, div_le_iff₀ w370961]
      push_cast
      constructor <;> linarith [ha.1, ha.2]
    rw [hm a, hc]
    push_cast
    ring_nf
  have hs := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := fun k : ℕ => ((k : ℝ) - r) * ϑ) (n := 2 * r) (f := fun a => w530770 (w560912.v777704 (z.step a)) u)
    fun k _ => w560912.w864124 z u _ _
  push_cast at hs
  rw [show (0 - (r : ℝ)) * ϑ = -(r * ϑ) by ring, show (2 * (r : ℝ) - r) * ϑ = r * ϑ by ring] at hs
  rw [← hs, Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k => ϑ * w530770 (w560912.v777704 (z.step (((k : ℝ) + 1 - r) * ϑ))) u)]
  exact Finset.sum_congr rfl fun k _ => w189907 k

theorem w433358 (w370961 : 0 < ϑ) (hz : w032032 z R) (hr : R ≤ r * ϑ) :
    w322661 (z.v189190 ϑ 0 w370961) ϑ (r * ϑ) := by
  simp only [w322661, w032032, w560912.w722726, sub_zero, zero_add]
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [mul_div_assoc, show ϑ * (⌈a / ϑ⌉ / ϑ) = (⌈a / ϑ⌉ : ℝ) by field_simp, Int.ceil_intCast]
  · rw [show -(r * ϑ) / ϑ = ((-(r : ℤ) : ℤ) : ℝ) by push_cast; field_simp, Int.ceil_intCast]
    exact top_unique (hz.1 ▸ z.anti (by push_cast; linarith))
  · exact hz.2 _ (by linarith [(div_le_iff₀' w370961).1 (Int.le_ceil (a / ϑ))])

end w357961.w080701.w936444
