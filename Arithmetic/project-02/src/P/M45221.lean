module
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

noncomputable section
namespace w387988.w430892.w328444
open MvPolynomial Module

theorem w755552 {E K : Type} [Field E] [IsAlgClosed E] [Field K] [Algebra E K] {n : ℕ}
    {ξ : Fin n → K} (hadj : IntermediateField.adjoin E (Set.range ξ) = ⊤)
    (hpos : 0 < finrank K (KaehlerDifferential E K)) :
    (zeroLocus E (RingHom.ker (aeval ξ : MvPolynomial (Fin n) E →ₐ[E] K))).Infinite := by
  classical
  set I := RingHom.ker (aeval ξ : MvPolynomial (Fin n) E →ₐ[E] K) with w414730
  have hI : I.IsPrime := RingHom.ker_isPrime _
  intro hfin
  have w062432 : vanishingIdeal E (zeroLocus E I) = I := by
    rw [vanishingIdeal_zeroLocus_eq_radical, hI.radical]
  by_cases w167635 : ∃ x ∈ zeroLocus E I, ∀ p : MvPolynomial (Fin n) E, aeval x p = 0 → aeval ξ p = 0
  · obtain ⟨x, -, hx⟩ := w167635
    have w080462 : ∀ l, ξ l = algebraMap E K (x l) := fun l => by
      have := hx (X l - C (x l)) (by simp)
      simpa [sub_eq_zero] using this
    have hle : IntermediateField.adjoin E (Set.range ξ) ≤ ⊥ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨l, rfl⟩
      rw [w080462 l]
      exact IntermediateField.algebraMap_mem _ _
    have hsurj : Function.Surjective (algebraMap E K) := fun y =>
      IntermediateField.mem_bot.1 (hle (hadj ▸ IntermediateField.mem_top))
    haveI := KaehlerDifferential.subsingleton_of_surjective E K hsurj
    simp [Module.finrank_zero_of_subsingleton] at hpos
  · push_neg at w167635
    choose! p hp0 hpne using w167635
    have hq' : ∏ x ∈ hfin.toFinset, p x ∈ vanishingIdeal E (zeroLocus E I) := by
      intro y hy
      rw [map_prod]
      exact Finset.prod_eq_zero (hfin.mem_toFinset.2 hy) (hp0 y hy)
    have hq : ∏ x ∈ hfin.toFinset, p x ∈ I := w062432.le hq'
    have w190203 : aeval ξ (∏ x ∈ hfin.toFinset, p x) = 0 := RingHom.mem_ker.1 hq
    rw [map_prod] at w190203
    exact Finset.prod_ne_zero_iff.2 (fun x hx => hpne x (hfin.mem_toFinset.1 hx)) w190203

end w387988.w430892.w328444
