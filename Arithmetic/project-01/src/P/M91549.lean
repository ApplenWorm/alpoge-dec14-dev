import P.M44601

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

private theorem w862840 {p : ℕ} [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) {k : ℕ}
    {N : Fin (k + 2) → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N) (a b : W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    v568159 p N (Fin.cons a (Fin.cons b 0) : Fin (k + 2) → W.M.F) s = a ⊞₂ b := by
  classical
  have w254759 : N 0 ≠ N 1 := hN.ne (by simp)
  unfold v568159
  refine (w080701.w144377 p _ s (N := {N 0, N 1}) ?_ ?_).trans ?_
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro w hw hw'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
    rw [hN.extend_apply]
    refine Fin.cases (fun h => absurd rfl h.1) (fun i h => ?_) v hw'
    exact Fin.cases (fun h' => absurd rfl h'.2) (fun j _ => rfl) i h
  · refine (w080701.w357515 p _ s w254759).trans ?_
    rw [hN.extend_apply, hN.extend_apply]
    rfl

private theorem w102576 {p : ℕ} [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) {k : ℕ}
    {N : Fin k → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N) (z z' : Fin k → W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    dist (v568159 p N z s) (v568159 p N z' s) ≤ ∑ v, dist (z v) (z' v) := by
  classical
  unfold v568159
  refine (w080701.w228926 p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hN.injOn]
  simp only [hN.extend_apply]

theorem w514070 : w910544 := by
  intro p _ _ W k N u s hN
  have hK : Function.Injective (fun v => w910115 (N v : ZMod p)) := fun v w h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  set u' : Fin (k + 2) → W.M.F := Fin.cons (u 0) (Fin.cons (u 1) 0)
  have w286148 := w862840 W hK (u 0) (u 1) (w356867 s)
  calc dist (v568159 p (fun v => w910115 (N v : ZMod p)) u (w356867 s)) (u 0 ⊞₂ u 1)
      = dist (v568159 p (fun v => w910115 (N v : ZMod p)) u (w356867 s))
          (v568159 p (fun v => w910115 (N v : ZMod p)) u' (w356867 s)) := by rw [w286148]
    _ ≤ ∑ v, dist (u v) (u' v) := w102576 W hK u u' _
    _ = ∑ v : Fin k, w903466.w225675 (u v.succ.succ) := by
      simp [Fin.sum_univ_succ, u', w903466.w225675]

end w439130.w906888.w565755.w569116
