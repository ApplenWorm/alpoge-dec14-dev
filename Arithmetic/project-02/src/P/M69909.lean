import P.M26786

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace w439130.w705092.Field

variable {k K : Type} [Field k] [Field K] [Algebra k K]

variable {j : K →ₐ[k] k⸨X⸩} {y : K}

theorem w402279 (hy : w096939 j y) (h : (j y).order < 0) (f : K) :
    w096939 j f ↔ IsIntegral (Algebra.adjoin k {y}) f := by
  rw [w856997]
  exact ⟨fun hf P hP w883883 => hf P hP ⟨y, w883883, h⟩, fun hf P hP hz => hf P hP (hy P hP hz)⟩

theorem w738002 (hp : ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → (∀ y ∈ P, 0 ≤ (j y).order) →
    ∀ y, 0 ≤ (j y).order → y ∈ P) (h : (j y).order < 0) {f : K} (hf : w096939 j f) (m : ℕ) :
    IsIntegral (Algebra.adjoin k {y⁻¹}) (f / y ^ m) ↔ m * (j y).order ≤ (j f).order := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  have key : 0 ≤ (j (f / y ^ m)).order ↔ m * (j y).order ≤ (j f).order := by
    rcases eq_or_ne f 0 with rfl | h0
    · simpa using mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) h.le
    · rw [div_eq_mul_inv, w962864 j h0 (inv_ne_zero (pow_ne_zero m hy)), w205033, w338345]
      omega
  rw [w856997, ← key]
  refine ⟨fun H => ?_, fun H P hP w883883 => ?_⟩
  · obtain ⟨P, hP⟩ := w548217 j
    refine (hP _).1 (H P (fun a => (hP _).2 (w233286 j a).ge) ((hP _).2 ?_))
    rw [w205033]
    omega
  · by_cases hz : ∃ z ∈ P, (j z).order < 0
    · rw [div_eq_mul_inv, ← inv_pow]
      exact mul_mem (hf P hP hz) (pow_mem w883883 m)
    · exact hp P hP (fun z w138866 => not_lt.1 fun h => hz ⟨z, w138866, h⟩) _ H

theorem w202280 {g : ℕ} (hg : w782387 k K g) (hp : ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) →
    (∀ y ∈ P, 0 ≤ (j y).order) → ∀ y, 0 ≤ (j y).order → y ∈ P) {f : K} (hf : w096939 j f) : (j f).order ≤ 0 := by
  by_contra h
  obtain ⟨a, rfl⟩ := w719892 hg (f := f) fun P hP => by
    by_cases hz : ∃ z ∈ P, (j z).order < 0
    · exact hf P hP hz
    · exact hp P hP (fun z w138866 => not_lt.1 fun h => hz ⟨z, w138866, h⟩) _ (not_le.1 h).le
  exact h (w233286 j a).le

theorem w468740 (hr : ∀ z, z ∈ w801563 j ↔ ∃ f, w096939 j f ∧ j f = z) (hy : w096939 j y)
    (h : (j y).order < 0) (hc : IsIntegrallyClosed (integralClosure (Algebra.adjoin k {y}) K)) :
    IsIntegrallyClosed (w801563 j) := by
  let e : integralClosure (Algebra.adjoin k {y}) K →+* w801563 j :=
    ((j : K →+* k⸨X⸩).comp (integralClosure (Algebra.adjoin k {y}) K).val.toRingHom).codRestrict (w801563 j)
      fun f => (hr _).2 ⟨f, (w402279 hy h _).2 f.2, rfl⟩
  refine IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective e ⟨fun a b hab => ?_, fun z => ?_⟩)
  · exact Subtype.ext (j.injective (congrArg Subtype.val hab))
  · obtain ⟨f, hf, hz⟩ := (hr _).1 z.2
    exact ⟨⟨f, (w402279 hy h _).1 hf⟩, Subtype.ext hz⟩

end w439130.w705092.Field
