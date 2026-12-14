module
public import P.M66912
public import Mathlib.NumberTheory.NumberField.Discriminant.Different

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField

private lemma w660090 (q : Ideal (𝓞 ℚ)) [q.IsPrime] :
    Algebra.IsUnramifiedAt ℤ q := by
  have : Algebra.FormallyUnramified ℤ (𝓞 ℚ) := Algebra.FormallyUnramified.of_surjective
    (Algebra.ofId ℤ (𝓞 ℚ)) (fun x => ⟨Rat.ringOfIntegersEquiv x, by
      apply Rat.ringOfIntegersEquiv.injective; simp⟩)
  exact Algebra.FormallyUnramified.comp ℤ (𝓞 ℚ) (Localization.AtPrime q)

theorem w138119 {F : Type} [Field F] [NumberField F] {l : ℕ}
    (hl : l.Prime) (h : (l : ℤ) ∣ discr F) :
    ∃ P : HeightOneSpectrum (𝓞 F), (l : 𝓞 F) ∈ P.asIdeal ∧
      1 < P.asIdeal.ramificationIdx (𝓞 ℚ) := by
  have hp : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  have h' := mt (not_dvd_discr_iff_forall_liesOver F (𝓞 F) hp).mpr (not_not.mpr h)
  push Not at h'
  obtain ⟨P, w022361, hPl, w577635⟩ := h'
  have w464893 : (l : 𝓞 F) ∈ P := by
    have : (l : ℤ) ∈ P.under ℤ := hPl.over ▸ Ideal.mem_span_singleton_self _
    simpa [Ideal.mem_comap] using this
  have w713276 : P ≠ ⊥ := fun hb => by
    rw [hb, Ideal.mem_bot, Nat.cast_eq_zero] at w464893
    exact hl.ne_zero w464893
  have he1 : P.ramificationIdx ℤ ≠ 1 := fun he => w577635 (Ideal.ramificationIdx_eq_one_iff.mp he)
  have he : 1 < P.ramificationIdx ℤ := by
    have := Ideal.ramificationIdx_pos P ℤ
    omega
  have : Algebra.IsUnramifiedAt ℤ (P.under (𝓞 ℚ)) := w660090 _
  have hq : (P.under (𝓞 ℚ)).ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one _ ℤ
  have ht := Ideal.ramificationIdx_tower (R := ℤ) (P.under (𝓞 ℚ)) P
  rw [hq, one_mul] at ht
  exact ⟨⟨P, w022361.isPrime, w713276⟩, w464893, ht ▸ he⟩

end w387988.v622112
