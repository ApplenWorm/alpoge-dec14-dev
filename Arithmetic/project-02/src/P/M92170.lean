import P.M74246
import P.M66878

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E
open w439130.G (w036615 w536022)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem w985013 (z : ι → ℤ) (F : w536022 dep → v936915) :
    G.v099498 dep z F = v987712 (w628006 (fun β : w036615 dep => (β, false)) (fun β => (β, true)) fun β => z (G.w036615.v153197 β)) F := by
  funext x ω
  rcases x with ⟨β, _ | _⟩
  · simp [G.v099498, v987712, w628006]
  · simp [G.v099498, v987712, w628006]

theorem w364602 : v405171 (fun β : w036615 dep => ((β, false) : w536022 dep)) fun β => (β, true) :=
  ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩

theorem w180352 {n : ℕ} (s t : w036615 dep → ℝ≥0) (ξ : ℝ≥0) (β : w036615 dep) (hst : s β ≤ t β) (l : ℕ) :
    w499190 (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, false), j)) l ≤ w499190 (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, true), j)) l := by
  unfold w499190
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt]
  split_ifs <;> (try simp_all) <;> exact mul_le_mul_of_nonneg_left hst ξ.2

theorem w162663 : w039032 := by
  intro _ w265442 A d n K ι _ _ dep F z s t ξ y e i m hst
  rw [w985013]
  refine w265442 K (fun β : w036615 dep => ((β, false) : w536022 dep)) (fun β => (β, true)) (fun β => z (G.w036615.v153197 β)) F _ y e i m
    w364602 fun β => ?_
  rcases hst β with h | h
  · exact Or.inr (w180352 s t ξ β h)
  · exact Or.inl h

end w439130.E.w816080
