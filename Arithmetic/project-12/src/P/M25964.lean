module

public import P.M12905
public import P.M90316
import P.M81457

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466
variable {p : ℕ} [Fact p.Prime]

theorem w690612 {M : w322504.{0} (w702044 p)} {Ξ w264715 : M.F} (w943557 : w560912.w880964 Ξ w264715) (C : Finset (OnePoint (ZMod p)))
    {x y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ C, w560912.w746031 Ξ w264715 (y v)) (h : ∀ v ∈ C, w623087 Ξ (x v) (y v)) (s) :
    w225675 (v812354 p C x s) ≤ w225675 (v812354 p C y s) ∧
      (w225675 (v812354 p C y s) ≤ w225675 (v812354 p C x s) → 3 ≤ C.card → s ∉ C → w623087 Ξ (v812354 p C x s) (v812354 p C y s)) := by
  obtain ⟨N, d, V', w779923, bot⟩ := w484135 Ξ
  have w118672 : v812354 p C (fun v => d.w392085 (x v)) s = d.w392085 (v812354 p C y s) := by
    rw [bot C y s (w494516 w943557 hy s).le]
    exact w996528 (fun v w573381 => dist_eq_zero.1 ((w271828 w779923 _ _).symm.trans (h v w573381))) s
  have w864227 : w225675 (v812354 p C (fun v => d.w392085 (x v)) s) = w225675 (v812354 p C y s) := by
    rw [w118672]
    exact (w560912.w023146 (d.w779923 Unit) (d.w554937 Unit) (d.w572680 Unit) (v812354 p C y s) 0).2
  let x' : OnePoint (w702044 p) → M.F := fun v => x (Function.invFun (v343061 p) v)
  refine ⟨(w957143 p (C.map (v343061 p)) x' (v343061 p s) d (v343061 p s)).trans w864227.le, fun le h3 hs => ?_⟩
  rw [w623087, w271828 w779923, ← w118672, dist_eq_zero]
  exact w220537 p (C.map (v343061 p)) x' d (s := v343061 p s) (by simpa using h3) (by simpa using hs) (w864227.trans_le le)

end w357961.w080701
