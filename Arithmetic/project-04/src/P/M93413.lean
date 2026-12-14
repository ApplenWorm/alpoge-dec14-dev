import P.M96061

namespace w439130.w733592.w419072

theorem w840000 {L K ι : Type} [Field L] [CharZero L] [Field K] [CharZero K] (φ : L →+* K)
    (x : ι → L) (hx : IsTranscendenceBasis ℚ x) :
    IsTranscendenceBasis ℚ (fun i => (⟨φ (x i), ⟨x i, rfl⟩⟩ : φ.toRatAlgHom.fieldRange)) :=
  (AlgEquiv.ofInjectiveField φ.toRatAlgHom).isTranscendenceBasis hx

end w439130.w733592.w419072
