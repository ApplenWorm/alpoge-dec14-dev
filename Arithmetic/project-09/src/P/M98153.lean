module

public import P.M17602
import P.M65838
import P.M05623

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace w357961.w080701.w839857
open w903466 w560912
variable {L : Type*} [w694147 L] {n n' x y : w560912 L}

theorem w035993 (x y : w560912 L) : (x ⊓ y).v008408 = (w663959 x y).map fun p => min p.1 p.2 :=
  w556583 _ fun a => by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, w342281, ← w076839]
    congr 1
    ext p
    simp [Prod.le_def]

theorem v840650 (x y : w560912 L) (r : ℝ) :
    ∫ p, max (p.2 - p.1 - r) 0 ∂w663959 x y = y.v463997 - (x.v933416 r ⊓ y).v463997 := by
  have int : Integrable (fun p : ℝ × ℝ => min (p.1 + r) p.2) (w663959 x y) :=
    ((w811940 x y).add (integrable_const r)).inf (w495244 x y)
  rw [w734201 x y, v463997, w035993, integral_map (by fun_prop) (by fun_prop), w773476,
    integral_map (by fun_prop) (by fun_prop), ← integral_sub (w495244 x y) int]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem w338662 (h : w880964 n n') (hx : w746031 n n' x) (hy : w746031 n n' y) :
    ((x ⊞₂ n) ⊓ (y ⊞₂ n)).v463997 = (x ⊓ y).v463997 + n.v463997 := by
  refine le_antisymm ?_ ?_
  · have le : (x ⊞₂ n) ⊓ (y ⊞₂ n) ⊞₂ n' ≤ x ⊓ y :=
      le_inf ((w570544 inf_le_left le_rfl).trans_eq (h.w527326 hx))
        ((w570544 inf_le_right le_rfl).trans_eq (h.w527326 hy))
    have := w132437 le
    rw [w115079, h.v463997] at this
    linarith
  · rw [← w115079]
    exact w132437 (le_inf (w570544 inf_le_left le_rfl) (w570544 inf_le_right le_rfl))

theorem w389155 (hx : w746031 n n' x) (r : ℝ) : w746031 n n' (x.v933416 r) := fun a => hx (a - r)

theorem w557837 (h : w880964 n n') (hx : w746031 n n' x) (hy : w746031 n n' y) :
    ((w663959 (x ⊞₂ n) (y ⊞₂ n)).map fun q => q.1 - q.2) = (w663959 x y).map fun q => q.1 - q.2 := by
  have int : ∀ u v : w560912 L, Integrable (fun t => t) ((w663959 u v).map fun q => q.1 - q.2) := fun u v =>
    (integrable_map_measure (by fun_prop) (by fun_prop)).2 ((w811940 u v).sub (w495244 u v))
  have cut : ∀ (u v : w560912 L) (r : ℝ), ∫ t, max (t - r) 0 ∂((w663959 u v).map fun q => q.1 - q.2) =
      u.v463997 - (v.v933416 r ⊓ u).v463997 := fun u v r => by
    rw [← v840650, w240448 v u, integral_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    rfl
  refine w496227.w720294 (int _ _) (int _ _) fun r => ?_
  rw [cut, cut, ← w861523, w338662 h (w389155 hy r) hx, w115079]
  ring

end w357961.w080701.w839857
