import Mathlib
set_option autoImplicit false

namespace w675311.B.w355143

theorem v807956 {B L : Type} [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [Field L] [Algebra B L] [IsFractionRing B L] {M : B} (M0 : M ≠ 0) {t : L}
    (h : ∀ O : ValuationSubring L, (∀ s, algebraMap B L s ∈ O) → O.valuation (algebraMap B L M) = 1 → t ∈ O) : ∃ (k : ℕ) (s : B), algebraMap B L s = t * algebraMap B L M ^ k := by
  let C := Localization.subalgebra.ofField L (Submonoid.powers M) (powers_le_nonZeroDivisors_of_noZeroDivisors M0)
  have i : IsIntegral C t := by
    by_contra n
    have : IsIntegrallyClosedIn (integralClosure C L).toSubring L := inferInstanceAs (IsIntegrallyClosedIn (integralClosure C L) L)
    obtain ⟨O, le, o⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure C L).toSubring) (x := t) n
    have m : ∀ s ∈ C, s ∈ O := fun s hs => le (isIntegral_algebraMap (R := C) (A := L) (x := ⟨s, hs⟩))
    have a : ∀ s, algebraMap B L s ∈ O := fun s => m _ (C.algebraMap_mem s)
    have b := (O.valuation_le_one_iff _).2 (m (algebraMap B L M)⁻¹ ⟨1, M, Submonoid.mem_powers M, by rw [map_one, one_mul]⟩)
    rw [map_inv₀, inv_le_one₀ ((O.valuation.pos_iff).2 ((map_ne_zero_iff _ (IsFractionRing.injective B L)).2 M0))] at b
    exact o (h O a (((O.valuation_le_one_iff _).2 (a M)).antisymm b))
  obtain ⟨⟨_, k, rfl⟩, j⟩ := i.exists_multiple_integral_of_isLocalization (Submonoid.powers M)
  obtain ⟨s, hs⟩ := IsIntegrallyClosed.isIntegral_iff.1 j
  exact ⟨k, s, by rw [hs, Submonoid.smul_def, Algebra.smul_def, map_pow, mul_comm]⟩

theorem top {L : Type} [Field L] {t : L} (h : t ≠ 0) : (⊤ : ValuationSubring L).valuation t = 1 := by
  have b := ((⊤ : ValuationSubring L).valuation_le_one_iff t⁻¹).2 (ValuationSubring.mem_top _)
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 h)] at b
  exact ((ValuationSubring.valuation_le_one_iff _ t).2 (ValuationSubring.mem_top _)).antisymm b
end w675311.B.w355143
