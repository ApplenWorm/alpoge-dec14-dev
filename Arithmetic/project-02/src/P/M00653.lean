import P.M87277
import P.M50120

noncomputable section

namespace w439130.w902588.Height

open Module

namespace w237900

theorem w929074 (hL : w325526) {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [w030724 Ω F]
    (X : Frame Ω F) (hg : 2 ≤ w236986 Ω F) {c : ℤ} (hc : 2 ≤ c) :
    (finrank Ω (X.R c 0) : ℝ) = (2 * c - 1) * ((w236986 Ω F : ℝ) - 1) := by
  have hK := hL.w350606 Ω F X
  have w795580 : (c • X.K + 0).v957260 = c * (2 * (w236986 Ω F : ℤ) - 2) := by
    rw [add_zero, v211053.w276862, hK]
  have hlt : 2 * (w236986 Ω F : ℤ) - 2 < (c • X.K + 0).v957260 := by
    rw [w795580]
    have : (2 : ℤ) ≤ w236986 Ω F := by exact_mod_cast hg
    nlinarith
  have h := hL.w556807 Ω F (c • X.K + 0) hlt
  rw [w795580] at h
  have h' : ((finrank Ω (X.R c 0) : ℤ) : ℝ) =
      ((c * (2 * (w236986 Ω F : ℤ) - 2) + 1 - w236986 Ω F : ℤ) : ℝ) := by
    rw [← h]; rfl
  push_cast at h'
  rw [h']
  ring

end w237900

theorem w041241 : w587350 := by
  intro hL hA hB hM L Ω F _ _ _ _ _ _ t ht hg C c hc
  have hr := w237900.w929074 hL C.X hg hc
  have hpos : (0 : ℝ) < finrank Ω (C.X.R c 0) := by
    rw [hr]
    have : (2 : ℝ) ≤ w236986 Ω F := by exact_mod_cast hg
    have : (2 : ℝ) ≤ c := by exact_mod_cast hc
    nlinarith
  have w713276 : C.X.R c 0 ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hpos
    simp at hpos
  obtain ⟨w057948, -⟩ := hB L Ω F t ht hg C c hc
  obtain ⟨v, w573381, w961853, w387345⟩ := (hA.degree L Ω t ht F F F).small (C.ν c) (C.X.R c 0) 1 w057948 w713276 one_pos
  refine ⟨v, w573381, w961853, ?_⟩
  rw [← (hM L Ω F t ht hg C).2.2 c hc, ← hr]
  rw [div_sub_one hpos.ne', div_le_iff₀ hpos] at w387345
  linarith

end w439130.w902588.Height
