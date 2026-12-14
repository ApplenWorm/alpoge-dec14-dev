import P.M49207

noncomputable section
namespace w439130.w906888
open NumberField NumberField.mixedEmbedding Module
open scoped Classical

variable (F : Type) [Field F] [NumberField F]

abbrev w987474 := WithLp 2 (euclidean.mixedSpace F × euclidean.mixedSpace F)

def w381272 (x : mixedSpace F) (ε : ℝ) : F × F →+ w987474 F where
  toFun p := WithLp.toLp 2 ((euclidean.toMixed F).symm (ε • mixedEmbedding F p.1),
    (euclidean.toMixed F).symm (ε⁻¹ • (mixedEmbedding F p.2 + x * mixedEmbedding F p.1)))
  map_zero' := by simp
  map_add' p q := by
    rw [← WithLp.toLp_add]
    congr 1
    ext1
    · simp [smul_add]
    · simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add, smul_add, Prod.snd_add]
      abel

def v771694 (u v : mixedSpace F) : ℝ :=
  ∑ w : {w : InfinitePlace F // w.IsReal}, u.1 w * v.1 w + ∑ w : {w : InfinitePlace F // w.IsComplex}, 2 * (u.2 w * v.2 w).re

end w439130.w906888
