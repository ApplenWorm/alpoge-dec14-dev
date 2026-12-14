module

public import P.M80258
import P.M11502
import P.M02727

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w560912
variable {L : Type*} [w694147 L]
theorem w878745 (x : w560912 L) : w823143 x x = 0 := w371586.w878745 x
theorem w379937 (x y : w560912 L) : w823143 x y = w823143 y x := by
  simp only [w823143, add_comm]
theorem w086928 (x y z : w560912 L) : w823143 x z ≤ w823143 x y + w823143 y z :=
  w371586.w086928 x y z
theorem w942991 {x y : w560912 L} (h : w823143 x y = 0) : x = y := w371586.w942991 h
instance : MetricSpace (w560912 L) where
  dist := w823143
  dist_self := w878745
  dist_comm := w379937
  dist_triangle := w086928
  eq_of_dist_eq_zero := w942991
theorem w299754 (x y : w560912 L) :
    dist x y = √(2 * ∫ r in Set.Ioi (0:ℝ), (w282760 x y r + w282760 y x r)) := rfl
theorem w375710 (x y : w560912 L) : dist x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂w663959 x y := w616879 x y
theorem w575189 (x y : w560912 L) : Integrable (fun a => w919496.v560712 (x.step a) (y.step a)) ∧
    ∫ a, w919496.v560712 (x.step a) (y.step a) ≤ √(v296260 L) * dist x y :=
  ⟨w371586.w543354 x y, w371586.w575189 x y⟩
theorem w095859 (x : w560912 L) {ε : ℝ} (hε : 0 < ε) : ∃ y : w560912 L,
    (Set.range y.step).Finite ∧
    (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧ dist x y < ε :=
  w371586.w095859 x hε
theorem w905942 : Dense {x : w560912 L | (Set.range x.step).Finite} := by
  refine Metric.dense_iff.2 fun x ε hε => ?_
  obtain ⟨y, hy, -, hxy⟩ := w095859 x hε
  exact ⟨y, Metric.mem_ball'.2 hxy, hy⟩
theorem v452909 : CompleteSpace (w560912 L) :=
  Metric.complete_of_convergent_controlled_sequences (fun N => (1 / 2 : ℝ) ^ N)
    (fun _ => by positivity) fun u hu => by
      obtain ⟨y, hy⟩ := w371586.w613138 u hu
      exact ⟨y, tendsto_iff_dist_tendsto_zero.2 hy⟩
theorem w166099 {x : ℕ → w560912 L} {y : w560912 L} (h : Tendsto x atTop (𝓝 y)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
    ∀ᵐ a, Tendsto (fun n => w919496.v560712 ((x (k n)).step a) (y.step a)) atTop (𝓝 0) :=
  w371586.w166099 (tendsto_iff_dist_tendsto_zero.1 h)
end w560912

end w357961
