import P.M06217
import P.M99874

noncomputable section

namespace w439130.w902588.v262029

open Module
open scoped NNReal Classical

open w880667 in
theorem w689499 : w186652 → w454377 → w290191 → v262029.w863515 := by
  intro G K N L Ω F _ _ _ _ _ _ t ht hg C
  have W := (w880667.done G K).1
  have w357546 := fun γ : Ω ≃ₐ[C.N.1] Ω => (W.w221004 Ω F C.X ⟨C.ρ γ, γ.toRingEquiv, C.w144029 γ⟩ (C.fix γ)).2
  obtain ⟨r, e, he, li, inv, -⟩ := w113920 G.w246212 L Ω F t ht hg C (C.X.R 1 0) (G.w482450.w581873 _ _ _)
    fun γ => (w357546 γ).1 1
  refine ⟨fun b => (w249069 G K N W.w460837 L Ω F t ht hg C b 1 zero_le_one).1, C.N, r, e, he,
    fun γ b b' h a => ((w357546 γ).2 1 b.1 b'.1 h _).trans (congrArg _ ?_),
    w988241 G K N W.w460837 (w460509 G.w482450) (w522998 G K.gaussSum) L Ω F t ht hg C 1 zero_le_one r e li
      fun j => he ▸ Submodule.subset_span ⟨j, rfl⟩⟩
  simp only [map_sum, Algebra.smul_def, map_mul, C.w144029, inv]

end w439130.w902588.v262029
