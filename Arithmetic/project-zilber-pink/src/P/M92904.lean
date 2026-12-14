module
public import P.M25131
public import P.M24021
public import P.M49982
public import P.M73990
public import P.M56202
public import P.M10549

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w883580.Field
open w357961 w903466 v767560

namespace v166225
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w629586 : ∃ c : ℝ, ∀ w809109 ≥ c, h.w308067 w809109 := by
  obtain ⟨C, hC⟩ := w264774.w388868 h
  refine ⟨C, fun w809109 w916902 => ?_⟩
  intro S₀ R B κ δ J I' w209012 w113729 w513829 hB w346530 hR hB0 hκ w169478 hδ w407098
  have hs : 0 < (B + 3) / κ := div_pos (by linarith) hκ
  have w874173 : 3 ≤ (B + 3) / κ := by
    rw [le_div_iff₀ hκ]
    linarith
  have hκs : κ * ((B + 3) / κ) = B + 3 := by field_simp
  have hinv : κ / (B + 3) = 1 / ((B + 3) / κ) := by rw [one_div_div]
  have w476953 : w510657 S₀ δ (R + 1) := by
    obtain ⟨h1, h2, h3⟩ := w113729
    refine ⟨h1, ?_, fun a ha => h3 a (by linarith)⟩
    exact top_le_iff.1 (h2 ▸ S₀.anti (by linarith))
  obtain ⟨w421579, ⟨w974013, w276320, K, hK, hKI⟩, w118234, w002142, w159613⟩ :=
    w264774.w261611
      {u : h.W.M.F | h.w152852 u ∧ w510657 u δ (R + 1) ∧ ∃ K : Finset v642603, w080701.w964890 K u ∧ Disjoint K I'}
      h.v319926 (fun u hu => h.w488754 hu.1) ⟨w209012, w476953, J, w513829, w346530.symm⟩ hB hs
  refine ⟨w421579, w974013, w276320, ⟨K, hK, hKI⟩, ?_, w118234, fun x hx hxm hxI hx0 => ?_⟩
  · have hd : dist w421579 S₀ * ((B + 3) / κ) ≤ κ * ((B + 3) / κ) := by
      rw [hκs]
      nlinarith [dist_nonneg (x := w421579) (y := S₀)]
    exact le_of_mul_le_mul_right hd hs
  · have := hC w421579 R ((B + 3) / κ) δ K I' w974013 w276320 hK hKI hR w874173 hδ (hinv ▸ w407098)
      (fun u hu1 hu2 hu3 => w159613 u ⟨hu1, hu2, hu3⟩) x hx hxm hxI (hinv ▸ hx0)
    have hl : 0 ≤ R * Real.log (2 * R / δ) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hm := mul_le_mul_of_nonneg_right w916902 hl
    nlinarith

end v166225

end w883580.Field
