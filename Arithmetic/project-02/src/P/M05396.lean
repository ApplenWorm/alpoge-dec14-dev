import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w041241 : w587350 := by
  intro T h1 h2 L Ω F _ _ _ _ _ _ t hB X b hg η hη
  obtain ⟨C, rfl⟩ := T.w537204.family L Ω F t hB X
  obtain ⟨S, M, hM, hS, -⟩ := T.w537204.w050415 L Ω F t hB hg C b
  let r : ℝ≥0 := ⟨Real.exp (-η), (Real.exp_pos _).le⟩
  have w575353 : r ≠ 0 := fun h => (Real.exp_pos (-η)).ne' (congrArg NNReal.toReal h)
  have r1 : w553964 r = η := (congrArg Neg.neg (Real.log_exp _)).trans (neg_neg η)
  have co := T.loc.coord L Ω F t hB C.X b S M hM.pre
  have x0 : ∀ β, M.v (S.w224517 β).1 (M.par β) ≠ 0 := fun β => (map_ne_zero _).mpr fun h => by
    have := (co β).2.2.1
    simp [h] at this
  obtain ⟨μ, c0, c1, c2⟩ := w267866.v607117 hB b (max_lt ((Finset.sup_lt_iff (f := fun β => M.v (S.w224517 β).1
    (M.par β)) (s := S.v259673) one_pos).mpr fun β h => (w607921 (x0 β)).mp ((co β).2.2.2 h).1)
    ((w607921 w575353).mp (r1 ▸ hη)))
  have w246440 : b.1 μ ≠ 0 := (map_ne_zero _).mpr c0
  obtain ⟨S₁, M₁, U, a1, a2⟩ := h1 L Ω F t hB C.X b S M hM.pre hS μ c0 c2 fun β h => not_le.mp fun h' =>
    (((Finset.le_sup (f := fun β => M.v (S.w224517 β).1 (M.par β)) h).trans (le_max_left _ _)).trans_lt c1).not_ge
      ((w240364 (x0 β) w246440).mp h')
  obtain ⟨S₂, M₂, E, a3, w560602⟩ := h2 L Ω F t hB C.X b S₁ M₁ a1 U μ c0 c2 a2
  exact ⟨S₂, M₂, E, μ, T.loc.fill L Ω F t hB C.X b S₂ M₂ a3, w560602,
    r1 ▸ (w240364 w246440 w575353).mpr ((le_max_right _ _).trans c1.le)⟩

end w439130.w893729.Loc
