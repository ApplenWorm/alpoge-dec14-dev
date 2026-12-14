import P.M83051

namespace w439130.w902588

open scoped Classical

open KaehlerDifferential

theorem w296537 : w283111 := by
  intro K L _ _ _ _ _ a
  have : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  have hbc : IsBaseChange L (map ℤ ℤ K L) := isBaseChange_of_formallyEtale ℤ K L
  let a' : Derivation ℤ K L := (Algebra.linearMap K L).compDer a
  let F : Ω[L⁄ℤ] →ₗ[L] L := hbc.lift a'.liftKaehlerDifferential
  refine ⟨F.compDer (D ℤ L), ?_, ?_⟩
  · intro c
    change F (D ℤ L (algebraMap K L c)) = _
    rw [← map_D ℤ ℤ K L c]
    erw [hbc.lift_eq]
    simp [a']
  · intro B hB
    ext x
    have key : B.liftKaehlerDifferential = F := by
      refine hbc.algHom_ext _ _ fun y => ?_
      have h := Derivation.liftKaehlerDifferential_unique
        ((B.liftKaehlerDifferential.restrictScalars K).comp (map ℤ ℤ K L))
        ((F.restrictScalars K).comp (map ℤ ℤ K L)) ?_
      · exact LinearMap.congr_fun h y
      · ext c
        change B.liftKaehlerDifferential (map ℤ ℤ K L (D ℤ K c)) = F (map ℤ ℤ K L (D ℤ K c))
        erw [hbc.lift_eq]
        rw [map_D, Derivation.liftKaehlerDifferential_comp_D, hB]
        simp [a']
    have := congrArg (fun G : Ω[L⁄ℤ] →ₗ[L] L => G (D ℤ L x)) key
    simpa using this

end w439130.w902588
