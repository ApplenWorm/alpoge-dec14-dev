module

public import P.M82919

@[expose] public section

namespace w920300.v335278.w334899

open NumberField IsDedekindDomain
open scoped Pointwise

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem w139192 (c τ : Gal(M/ℚ)) (p : ℕ) :
    w883580.w761053 M (τ * c * τ⁻¹) p = w883580.w761053 M c p := by
  unfold w883580.w761053
  split_ifs with h
  · congr 1
    refine congrArg Nat.cast (Nat.card_congr ?_)
    exact
      { toFun := fun P => ⟨τ⁻¹ • P.1,
          by obtain ⟨h1, h2⟩ := P.2.1; exact ⟨inferInstance, inferInstance⟩, by
            have hc := P.2.2.conj τ⁻¹
            have e : τ⁻¹ * (τ * c * τ⁻¹) * τ⁻¹⁻¹ = c := by group
            rw [e] at hc
            exact hc⟩
        invFun := fun P => ⟨τ • P.1,
          by obtain ⟨h1, h2⟩ := P.2.1; exact ⟨inferInstance, inferInstance⟩,
          P.2.2.conj τ⟩
        left_inv := fun P => Subtype.ext (smul_inv_smul τ P.1)
        right_inv := fun P => Subtype.ext (inv_smul_smul τ P.1) }
  · rfl

end w920300.v335278.w334899
