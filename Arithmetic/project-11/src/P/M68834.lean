module

public import P.M00392
public import P.M71103

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace w357961
open w903466

theorem w933887 {p q r p' q' r' : ℝ} (h₁ : p ^ 2 = p' ^ 2) (h₂ : p * q = p' * q')
    (h₃ : q ^ 2 + r ^ 2 = q' ^ 2 + r' ^ 2) (a b : ℝ) : w585380 p q r a b = w585380 p' q' r' a b := by
  have law : w010032 p q r = w010032 p' q' r' := by
    refine w551483 (w709638 _ _ _) (w709638 _ _ _) fun s _ t _ => ?_
    rw [w921586, w921586]
    congr 2
    linear_combination s ^ 2 * h₁ + 2 * s * t * h₂ + t ^ 2 * h₃
  rw [← w697792, law, w697792]

theorem w587663 (p q r : ℝ) : ∫ z, z.1 ^ 2 ∂w010032 p q r = p ^ 2 := by
  have h := w030556 p 0 0
  rw [w795232 _ _ _ (by fun_prop)] at h ⊢
  simpa using h

theorem w501418 (p q r : ℝ) : ∫ z, z.2 ^ 2 ∂w010032 p q r = q ^ 2 + r ^ 2 := by
  have h := w030556 0 q r
  rw [w795232 _ _ _ (by fun_prop)] at h ⊢
  simpa only [zero_mul, zero_sub, neg_sq] using h

theorem w560912.w013809 {L : Type*} [w694147 L] {x y : w560912 L} {p q r : ℝ}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = w585380 p q r a b) :
    w225675 x ^ 2 = p ^ 2 ∧ w530770 x y = p * q ∧ w225675 y ^ 2 = q ^ 2 + r ^ 2 := by
  have law : w560912.w663959 x y = w010032 p q r :=
    w560912.w562734 _ _ fun a b => (w697792 p q r a b).trans (h a b).symm
  have fst : w225675 x ^ 2 = p ^ 2 := by
    rw [w560912.w748461, ← w560912.w687610 x y, integral_map (by fun_prop) (by fun_prop), law,
      w587663]
  have snd : w225675 y ^ 2 = q ^ 2 + r ^ 2 := by
    rw [w560912.w748461, ← w560912.w362420 x y, integral_map (by fun_prop) (by fun_prop), law,
      w501418]
  refine ⟨fst, ?_, snd⟩
  rw [w530770, fst, snd, w560912.w375710, law, w030556]
  ring

end w357961
