import P.M67198

noncomputable section
namespace w439130.w906888
open w357961 NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

theorem w883866 (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* v608917 P)) : s.card ≤ finrank ℚ 𝔽 := by
  have e : (𝓞 𝔽 →+* v608917 P) ≃ (𝓞 𝔽 →ₐ[ℤ] v608917 P) := RingHom.equivIntAlgHom _ _
  have : Finite (𝓞 𝔽 →+* v608917 P) := Finite.of_equiv _ e.symm
  calc s.card ≤ Nat.card (𝓞 𝔽 →+* v608917 P) :=
        (Nat.card_eq_finsetCard s).symm.trans_le (Finite.card_subtype_le _)
    _ = Nat.card (𝓞 𝔽 →ₐ[ℤ] v608917 P) := Nat.card_congr e
    _ ≤ finrank ℤ (𝓞 𝔽) := card_algHom_le_finrank ℤ (𝓞 𝔽) (v608917 P)
    _ = finrank ℚ 𝔽 := RingOfIntegers.rank 𝔽

end w439130.w906888
