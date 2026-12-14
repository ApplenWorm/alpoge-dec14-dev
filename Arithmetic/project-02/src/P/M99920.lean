import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w975219 : w134783 := by
  intro T h1 h2 h3 L Ω F _ _ _ _ _ _ t₀ hB X β hg s b hb r u ξ hξ ε hε
  obtain ⟨C, rfl⟩ := T.w537204.family L Ω F t₀ hB X
  obtain ⟨S, M, hM, hS, -⟩ := T.w537204.w050415 L Ω F t₀ hB hg C β
  have hP : w740853 C.X β.1 M ∅ := ⟨hM, Finset.empty_subset _, fun γ => by
    obtain ⟨s, s1, s2⟩ := (h1 L Ω F t₀ hB hg C.X β S M hM hS 3).1 le_rfl γ
    exact ⟨s, s1.1, s1.2, s2⟩, by simp⟩
  obtain ⟨p0, p1⟩ := T.val.pole Ω (v115716 β.1) s r b u 1 (fun _ => NNReal.coe_nonneg _) (by simp)
  have := h3 L Ω F t₀ hB C.X β hg s b hb r u ξ S M ∅ _ p0 hP hξ fun η hη a => by
    obtain ⟨Λ, a1, a2⟩ := T.val.w238191 Ω F C.X s b hb β.1 η hη.1
    rw [hξ a η hη.1, a2]
    refine NNReal.coe_le_coe.mpr (β.1.map_sum_le (g := ⟨_, (Real.exp_pos _).le⟩) fun π _ => ?_)
    have a3 : β.1 (Λ π) ≤ 1 := by
      exact_mod_cast ((a1 π).trans_eq (h2 L Ω F t₀ hB C.X β hg s b hb 2 two_pos _ hη.1)).trans
        (NNReal.coe_le_coe.mpr hη.2.1)
    rw [map_mul]
    refine (mul_le_of_le_one_right' a3).trans (NNReal.coe_le_coe.mp ?_)
    have w560602 := (p1 _).mp le_rfl 1 le_rfl (fun _ => a) fun _ => π
    rwa [Matrix.det_unique] at w560602
  refine ⟨S, M, ∅, hP, ?_⟩
  have g2 : (0 : ℝ) ≤ 2 * w236986 Ω F - 2 := by
    have : (2 : ℝ) ≤ w236986 Ω F := by exact_mod_cast hg
    linarith
  rw [add_sub_cancel_left] at this
  simpa using (mul_le_mul_of_nonneg_left this g2).trans (le_add_of_nonneg_right hε.le)

end w439130.w893729.Loc
