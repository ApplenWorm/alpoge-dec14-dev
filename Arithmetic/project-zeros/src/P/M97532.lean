module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M86618

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w952985

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.Filter w920300.v193216

open Classical

variable {w : w883580.w178017}

theorem w553693 {Γ : Type} [Fintype Γ] (c a b a' b' : ℝ≥0) (ha : c * a = a') (hb : c * b = b')
    (z : w889322 w Γ) :
    w623087 (w889322.smul c (v477383.add (w889322.w780036 a) (w889322.smul b z))) (v477383.add (w889322.w780036 a') (w889322.smul b' z)) 0 := by
  intro X _
  subst ha hb
  simp only [w889322.smul, v477383.add, w889322.w883630, w889322.w780036]
  rw [w903466.w658576, smul_smul, smul_smul, dist_self]

end w920300.v599355.w952985
