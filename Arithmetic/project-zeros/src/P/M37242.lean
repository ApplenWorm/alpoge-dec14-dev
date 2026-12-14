module

public import P.M51426
public import P.M71561

@[expose] public section

noncomputable section

namespace w920300.w196431

open w357961 w357961.w903466 w357961.w080701 w883580.Field w920300.w196431.v556251
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w973297 : ∃ C : ℝ, 0 < C ∧ ∀ (h : v166225 L) (w809109 : ℝ) (m0 : ℕ), v602443 h w809109 m0 →
    ∀ (p : v921748 L) (s : v750023 h p) (x : h.W.M.F) (R B : ℝ), h.IsRat x R B → 1 ≤ R →
      w225675 (w962033 x) * (1 + h.w866283 p * s.v725453) ≤ 1 →
        h.w866283 p * (h.v485645 p).b ((w590413 h.toExt).φ x) s.v749107 ≤
          B + 1 + C * w809109 * R * Real.log (2 * R * (1 + h.w866283 p * s.v725453)) ^ 2 := by
  classical
  obtain ⟨C, hC, hF⟩ := w920300.w379801.v089797 (L := L)
  refine ⟨C, hC, fun h w809109 m0 hL p s x R B hx hR w387345 => ?_⟩
  let e : ∀ q : v921748 L, v750023 h q := fun q => ⟨[], by simp, by simp, by simp⟩
  let S : ∀ q : v921748 L, w379801 h (w590413 h.toExt) q := Function.update (fun q => (e q).v963957) p s.v963957
  have hSp : S p = s.v963957 := by simp [S]
  have w125360 : v384309 S {p} = h.w866283 p * s.v725453 := by
    simp [v384309, hSp, v750023.w171285]
  have hHs : w357067 S {p} x = h.v319926 x - h.w866283 p * s.v187697 x := by
    simp only [w357067, Finset.sum_singleton, hSp]
    rfl
  have hoff : s.v187697 x = (h.v485645 p).b ((w590413 h.toExt).φ x) s.v749107 := by
    have hc : x.w219048 = x := by
      unfold w560912.w219048
      rw [hx.mean, neg_zero, w560912.w352774]
    simp only [v750023.v187697, hc]
  obtain ⟨h1, -⟩ := hF h w809109 m0 hL (w590413 h.toExt) S {p} x R B hx hR (by rwa [w125360])
  rw [hHs, w125360] at h1
  have hB := hx.ht
  rw [← hoff]
  linarith

end w920300.w196431
