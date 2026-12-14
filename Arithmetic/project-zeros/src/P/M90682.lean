module

public import P.M35235

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w953319

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w752037 (p : v921748 L) :
    ∃ w196953 : L ≃ₐ[ℚ] L, ∀ a : 𝓞 L, p.1.ι (w196953 • a) = p.1.ι a ^ (p.1.P : ℕ) := by
  classical
  set Q : Ideal (𝓞 L) := RingHom.ker p.1.ι with hQ
  have : Q.IsPrime := RingHom.ker_isPrime _
  have hPQ : (((p.1.P : ℕ) : ℤ) : 𝓞 L) ∈ Q := by
    rw [Int.cast_natCast]; exact w575112 _
  have w759951 : Q ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot, Int.cast_natCast, Nat.cast_eq_zero] at hPQ
    exact p.1.P.2.ne_zero hPQ
  have : Finite (𝓞 L ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q w759951
  have : Algebra.IsInvariant ℤ (𝓞 L) (L ≃ₐ[ℚ] L) := by
    refine ⟨fun b hb => ?_⟩
    have hfix : (b : L) ∈ (⊥ : IntermediateField ℚ L) := by
      rw [IsGalois.mem_bot_iff_fixed]
      intro g
      have := congrArg (fun x : 𝓞 L => (x : L)) (hb g)
      exact this
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hfix
    have hint : IsIntegral ℤ q := by
      have hb' : IsIntegral ℤ (b : L) := b.2
      rw [← hq] at hb'
      exact isIntegral_algebraMap_iff.mp hb'
    obtain ⟨n, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
    refine ⟨n, ?_⟩
    apply NumberField.RingOfIntegers.coe_injective
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply ℤ ℚ L]
    exact hq
  have w563765 : Q.under ℤ = Ideal.span {((p.1.P : ℕ) : ℤ)} := by
    have hmax : (Ideal.span {((p.1.P : ℕ) : ℤ)}).IsMaximal :=
      (Ideal.span_singleton_prime (by exact_mod_cast p.1.P.2.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp p.1.P.2) |>.isMaximal (by
          simp [p.1.P.2.ne_zero])
    refine (hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_).symm
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_comap.mpr (by simpa using hPQ)
  have hcard : Nat.card (ℤ ⧸ Q.under ℤ) = (p.1.P : ℕ) := by
    rw [w563765, Nat.card_congr (Int.quotientSpanNatEquivZMod _).toEquiv, Nat.card_zmod]
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (L ≃ₐ[ℚ] L) Q
  refine ⟨σ, fun a => ?_⟩
  have h := hσ a
  rw [hcard] at h
  have h' : p.1.ι (σ • a - a ^ (p.1.P : ℕ)) = 0 := h
  rw [map_sub, map_pow, sub_eq_zero] at h'
  exact h'

end w920300.w953319
