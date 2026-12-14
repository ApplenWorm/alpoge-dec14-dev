module

public import P.M25147
import P.M64333
import P.M86611

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w560912
variable {L : Type*} [w694147 L]
open w903466
theorem w469112.w957648 {J : Type} [Countable J] {x x' : J → w560912 L} (h : w469112 x x') :
    ∃ C : w420018 (J → ℝ) L,
      (∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) ∧
      ∀ S, (∀ j, w911999 (x j) (x' j) S) → C.w911999 S :=
  w748590.w957648 h
theorem w469112.w481693 {J : Type} [Fintype J] {x x' : J → w560912 L} (h : w469112 x x') :
    ∃ (ν : Measure (J → ℝ)) (_ : IsFiniteMeasure ν) (w499190 : Lp ℝ 2 ν → w560912 L), Isometry w499190 ∧
      (∀ f g, w499190 (f + g) = w499190 f ⊞₂ w499190 g) ∧ (∀ (c : ℝ≥0) f, w499190 ((c : ℝ) • f) = c • w499190 f) ∧
      (∀ j, ∃ f : Lp ℝ 2 ν, (f =ᵐ[ν] fun p => p j) ∧ w499190 f = x j ∧ w499190 (-f) = x' j) ∧
      (∀ f, (w499190 f).v008408 = ν.map f) ∧
      ∀ S, (∀ j, w911999 (x j) (x' j) S) → ∀ f, w911999 (w499190 f) (w499190 (-f)) S := by
  obtain ⟨C, hc, hk⟩ := w748590.w957648 h
  refine ⟨C.ν, inferInstance, C.w499190, C.w374301, C.w246466, fun c f => C.w308769 c f,
    fun j => w960171.w918359 C (measurable_pi_apply j) (hc j), C.w964579,
    fun S hS f => (C.w023243 S).1 (hk S hS) f⟩
theorem w638511 {J : Type} {x x' : J → w560912 L} (C : w420018 (J → ℝ) L)
    (h : ∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a)
    (j : J) :
    ∃ f : Lp ℝ 2 C.ν, (f =ᵐ[C.ν] fun p => p j) ∧ C.w499190 f = x j ∧ C.w499190 (-f) = x' j :=
  w960171.w918359 C (measurable_pi_apply j) (h j)
end w560912

end w357961
