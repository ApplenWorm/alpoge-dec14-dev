module

public import P.M00392
public import P.M71103

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace w357961
open w903466

theorem w933887 {p q r p' q' r' : ℝ} (h₁ : p ^ 2 = p' ^ 2) (h₂ : p * q = p' * q')
    (h₃ : q ^ 2 + r ^ 2 = q' ^ 2 + r' ^ 2) (a b : ℝ) :
    w585380 p q r a b = w585380 p' q' r' a b := by
  rw [← w697792, ← w697792, w551483 (w709638 p q r)
    (w709638 p' q' r') fun s _ t _ => ?_]
  have e : (s * p + t * q) ^ 2 + (t * r) ^ 2 = (s * p' + t * q') ^ 2 + (t * r') ^ 2 := by
    linear_combination s ^ 2 * h₁ + 2 * s * t * h₂ + t ^ 2 * h₃
  rw [w921586, w921586, e]

theorem w587663 (p q r : ℝ) : ∫ z, z.1 ^ 2 ∂w010032 p q r = p ^ 2 := by
  have h := w795232 p 0 0 (f := fun z => (z.1 - z.2) ^ 2) (by fun_prop)
  rw [w030556] at h
  simpa [w795232 p q r (f := fun z => z.1 ^ 2) (by fun_prop)] using h.symm

theorem w501418 (p q r : ℝ) :
    ∫ z, z.2 ^ 2 ∂w010032 p q r = q ^ 2 + r ^ 2 := by
  have h := w795232 0 q r (f := fun z => (z.1 - z.2) ^ 2) (by fun_prop)
  rw [w030556] at h
  simpa [w795232 p q r (f := fun z => z.2 ^ 2) (by fun_prop), ← neg_add_rev, neg_sq]
    using h.symm

theorem w560912.w013809 {L : Type*} [w694147 L] {x y : w560912 L} {p q r : ℝ}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = w585380 p q r a b) :
    w225675 x ^ 2 = p ^ 2 ∧ w530770 x y = p * q ∧ w225675 y ^ 2 = q ^ 2 + r ^ 2 := by
  have w451795 := w562734 x y fun a b => (w697792 p q r a b).trans (h a b).symm
  have hx : w225675 x ^ 2 = p ^ 2 := by
    rw [w748461, ← w687610 x y, integral_map (by fun_prop) (by fun_prop), w451795,
      w587663]
  have hy : w225675 y ^ 2 = q ^ 2 + r ^ 2 := by
    rw [w748461, ← w362420 x y, integral_map (by fun_prop) (by fun_prop), w451795,
      w501418]
  refine ⟨hx, ?_, hy⟩
  rw [w903466.w530770, hx, hy, w375710, w451795, w030556]
  ring

end w357961
