module

public import P.M85473
public import P.M13972

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w958371
variable {E : w541013 L} (F : E.w958371)

theorem w422855 (u v : E.w.W.M.F) :
    dist (E.w306712 u) (E.w306712 v) ≤ (E.A : ℝ) * dist u v := by
  have h1 := (E.S.v485645.w453492 (E.A • u) (E.A • v)).1
  have h2 : dist (E.A • u).w219048 (E.A • v).w219048 ≤ dist (E.A • u) (E.A • v) :=
    w560912.w473092 E.S.v485645.w136977 _ _
  calc dist (E.w306712 u) (E.w306712 v) ≤ dist (E.A • u) (E.A • v) := h1.trans h2
    _ = (E.A : ℝ) * dist u v := v039638 _ _ _

theorem w536411 : dist F.x' (E.w306712 F.p) ≤ (E.A : ℝ) * w225675 F.w145145 := by
  refine (w422855 _ _).trans (le_of_eq ?_)
  rw [dist_comm, w809199]

theorem w455484 (j : Fin F.M) : dist F.x' (F.w890725 j) ≤ (E.A : ℝ) * dist (F.w292559 j) F.w145145 := by
  refine (w422855 _ _).trans (mul_le_mul_of_nonneg_left ?_ (E.A).2)
  have h := w933315 F.p F.w145145 F.p (F.w292559 j)
  rw [dist_self, zero_add, dist_comm F.w145145] at h
  exact h

theorem w244117 {n n' : E.S.X} (hn : E.S.w907786 n = 0) (hn' : E.S.w907786 n' = 0) :
    |(E.S.b F.Y n - E.S.b F.w660904 n) - (E.S.b F.Y n' - E.S.b F.w660904 n')| ≤ w225675 F.w362432 * dist n n' := by
  have h := (E.S.v485645.w453492 F.Y F.w660904).2.2.2.2 n n' hn hn'
  have h2 : dist F.Y.w219048 F.w660904.w219048 ≤ w225675 F.w362432 := by
    refine (w560912.w473092 E.S.v485645.w136977 _ _).trans (le_of_eq ?_)
    rw [w958371.Y, w661912, dist_comm, w809199]
  exact h.trans (mul_le_mul_of_nonneg_right h2 dist_nonneg)

theorem w414613 (u : E.w.W.M.F) : E.S.w907786 (E.w306712 u) = 0 :=
  (E.S.v485645.w453492 (E.A • u) (E.A • u)).2.1

theorem w474508 : 0 ≤ F.w136254 := by
  have hM : (1 : ℝ) ≤ F.M := by exact_mod_cast F.w392930
  have : (F.M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
  exact mul_nonneg (sq_nonneg _) (by linarith)

theorem w168972 {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hc : ∀ j, dist (F.w292559 j) F.w145145 ≤ Real.sqrt (F.w136254 + δ))
    (w850081 : ∑ j, (E.S.b (F.w292559 j) F.w199037 - E.S.b F.w145145 F.w199037) ≤ (F.M : ℝ) * ε)
    (hβ : ∀ j, (E.A : ℝ) * F.w136254 - ε ≤ E.S.b (F.w292559 j) (F.w890725 j) - E.S.b F.w145145 (F.w890725 j)) :
    dist F.w199037 F.x' ^ 2 ≤ 3 * (E.A : ℝ) ^ 2 * δ + 4 * (E.A : ℝ) * ε := by
  have : Nonempty E.S.v485645.T.tow738040.X := ⟨E.S.v885041 0⟩
  have hs : (Finset.univ : Finset (Fin F.M)).Nonempty := ⟨⟨0, F.w392930⟩, Finset.mem_univ _⟩
  have hcard : ((Finset.univ : Finset (Fin F.M)).card : ℝ) = F.M := by simp
  refine v349236.w443555.w307552 E.S.v485645 hs F.w292559 F.w145145 F.w890725
    (fun j _ => ⟨E.S.v485645.w870149 _, w414613 _⟩) F.w474508 hδ hε (E.A).2 (fun j _ => hc j)
    (by rw [hcard]; exact w850081) (fun j _ => hβ j) ⟨E.S.v485645.w870149 _, w414613 _⟩ (fun j _ => ?_)
  exact (F.w455484 j).trans (mul_le_mul_of_nonneg_left (hc j) (E.A).2)

theorem w699561 (n : E.S.X) : E.S.b F.w145145 n = (F.M : ℝ)⁻¹ * E.S.b F.C n := by
  have h := E.S.v485645.w110835 ((F.M : ℝ≥0)⁻¹) 0 F.C n
  rw [w560912.w352774] at h
  simpa [w958371.w145145] using h


end w958371

end w920300.w541013

end
