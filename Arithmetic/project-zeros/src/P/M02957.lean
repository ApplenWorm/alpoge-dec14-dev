module

public import P.M23067
import P.M89674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w400859.w969117

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

theorem w456865 {N : ℕ} {J : Fin N → Finset v642603} (w513829 : Pairwise fun i j => Disjoint (J i) (J j))
    {u : Fin N → w.A.M.F} {R : ℝ} (hu : ∀ i, w.A.w152852 (u i)) (hR : ∀ i, w032032 (u i) R)
    (hw : ∀ i a, v747052.v968609 (w127576 w142571.v818032 w.A.F (J i)) Unit ((u i).step a)) (s : ℝ) :
    ∫ t, Real.exp (s * t) ∂(w381257 Finset.univ u).v008408 = ∏ i, ∫ t, Real.exp (s * t) ∂(u i).v008408 := by
  have h := (w745787.w132473 w513829 hu hw s Finset.univ.toList (Finset.nodup_toList _)).2.2
  rw [Finset.prod_map_toList] at h
  exact h

end w920300.w400859.w969117
