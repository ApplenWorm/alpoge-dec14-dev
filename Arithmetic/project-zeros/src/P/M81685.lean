module

public import P.M49428

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

@[ext] structure w560912 (L : Type*) [w694147 L] where
  step : ℝ → L
  anti : Antitone step
  left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
  top : ⨆ a, step a = ⊤
  bot : ⨅ a, step a = ⊥
  w143785 : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0)
  w394606 : IntegrableOn (fun a => a * (v296260 L - val (step a))) (Set.Iio 0)

structure w023178 {L : Type*} [w694147 L] (step : ℝ → L) : Prop where
  anti : Antitone step
  left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
  top : ⨆ a, step a = ⊤
  bot : ⨅ a, step a = ⊥
  w143785 : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0)
  w394606 : IntegrableOn (fun a => a * (v296260 L - val (step a))) (Set.Iio 0)

namespace w560912
variable {L : Type*} [w694147 L]
@[reducible] def v376620 (s : ℝ → L) (h : w023178 s) : w560912 L :=
  ⟨s, h.anti, h.left, h.top, h.bot, h.w143785, h.w394606⟩
theorem w567275 (x : w560912 L) : w023178 x.step :=
  ⟨x.anti, x.left, x.top, x.bot, x.w143785, x.w394606⟩
def w282760 (x y : w560912 L) (r : ℝ) : ℝ := ∫ a, w919496.rel (x.step a) (y.step (a - r))
def w823143 (x y : w560912 L) : ℝ := √(2 * ∫ r in Set.Ioi (0:ℝ), (w282760 x y r + w282760 y x r))
end w560912

end w357961
