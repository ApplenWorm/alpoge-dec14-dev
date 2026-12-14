import P.M67198

noncomputable section
namespace w439130.w906888
open w357961 NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

theorem w808876 (P : Nat.Primes) (𝔭 : Ideal (𝓞 𝔽)) (s : Finset (𝓞 𝔽 →+* w637941 P))
    (hs : ∀ ψ ∈ s, RingHom.ker ψ = 𝔭) : (P : ℕ) ^ s.card ∣ Ideal.absNorm 𝔭 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨w652736, w807459⟩
  · simp
  have hPf : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hle : ∀ ψ ∈ s, 𝔭 ≤ RingHom.ker ψ := fun ψ hψ => (hs ψ hψ).ge
  set g₀ : 𝓞 𝔽 ⧸ 𝔭 →+* w637941 P := Ideal.Quotient.lift 𝔭 w652736 (fun a ha => hle w652736 w807459 ha)
  have w145106 : Function.Injective g₀ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hs w652736 w807459]
    exact hx
  have hchar : CharP (𝓞 𝔽 ⧸ 𝔭) (P : ℕ) := ⟨fun x => by
    rw [← map_eq_zero_iff g₀ w145106, map_natCast, CharP.cast_eq_zero_iff (w637941 P) (P : ℕ)]⟩
  have w224487 : ((P : ℕ) : 𝓞 𝔽) ∈ 𝔭 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, CharP.cast_eq_zero]
  have w713276 : 𝔭 ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at w224487
    exact P.2.ne_zero w224487
  have hnorm : Ideal.absNorm 𝔭 = Nat.card (𝓞 𝔽 ⧸ 𝔭) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have : Finite (𝓞 𝔽 ⧸ 𝔭) := Nat.finite_of_card_ne_zero (by
    rw [← hnorm]; exact (Ideal.absNorm_eq_zero_iff).not.mpr w713276)
  let : Algebra (ZMod (P : ℕ)) (𝓞 𝔽 ⧸ 𝔭) := (ZMod.castHom dvd_rfl (𝓞 𝔽 ⧸ 𝔭)).toAlgebra
  have : Module.Finite (ZMod (P : ℕ)) (𝓞 𝔽 ⧸ 𝔭) := Module.Finite.of_finite
  let F : s → (𝓞 𝔽 ⧸ 𝔭) →ₐ[ZMod (P : ℕ)] w637941 P := fun ψ =>
    { Ideal.Quotient.lift 𝔭 ψ.1 (fun a ha => hle ψ.1 ψ.2 ha) with
      commutes' := fun r => RingHom.congr_fun (RingHom.ext_zmod
        ((Ideal.Quotient.lift 𝔭 ψ.1 (fun a ha => hle ψ.1 ψ.2 ha)).comp
          (algebraMap (ZMod (P : ℕ)) (𝓞 𝔽 ⧸ 𝔭))) (algebraMap (ZMod (P : ℕ)) (w637941 P))) r }
  have hF : Function.Injective F := by
    intro ψ φ h
    apply Subtype.ext
    ext a
    have := congrArg (fun f : (𝓞 𝔽 ⧸ 𝔭) →ₐ[ZMod (P : ℕ)] w637941 P => f (Ideal.Quotient.mk 𝔭 a)) h
    exact this
  have hcard : s.card ≤ Module.finrank (ZMod (P : ℕ)) (𝓞 𝔽 ⧸ 𝔭) := by
    rw [← Nat.card_eq_finsetCard]
    exact (Nat.card_le_card_of_injective F hF).trans (card_algHom_le_finrank _ _ _)
  rw [hnorm, Module.natCard_eq_pow_finrank (K := ZMod (P : ℕ)), Nat.card_zmod]
  exact Nat.pow_dvd_pow _ hcard

end w439130.w906888
