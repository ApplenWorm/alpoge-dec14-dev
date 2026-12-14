module
public import P.M73945
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.RingTheory.Localization.Cardinality

@[expose] public section

namespace w387988

open Cardinal

private abbrev w230959 (K : Type) [Field K] : Type :=
  FractionRing (MvPolynomial ℂ K)

private abbrev w125491 (K : Type) [Field K] : Type :=
  AlgebraicClosure (w230959 K)

private theorem w032933 (K : Type) [Field K] [Countable K] :
    #(w125491 K) = #ℂ := by
  apply le_antisymm
  · calc #(w125491 K)
        ≤ max #(w230959 K) ℵ₀ :=
          Algebra.IsAlgebraic.cardinalMk_le_max _ _
      _ = max #(MvPolynomial ℂ K) ℵ₀ := by rw [Cardinal.mk_fractionRing]
      _ ≤ max (#K ⊔ #ℂ ⊔ ℵ₀) ℵ₀ := max_le_max MvPolynomial.cardinalMk_le_max le_rfl
      _ = #ℂ := by
          have hK : #K ≤ 𝔠 := Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum
          simp [hK, Cardinal.aleph0_le_continuum]
  · let f : ℂ → w125491 K := fun z ↦
      algebraMap (w230959 K) (w125491 K)
        (algebraMap (MvPolynomial ℂ K) (w230959 K) (MvPolynomial.X z))
    have hf : Function.Injective f :=
      (algebraMap (w230959 K) (w125491 K)).injective.comp
        ((IsFractionRing.injective (MvPolynomial ℂ K) (w230959 K)).comp
          MvPolynomial.X_injective)
    exact Cardinal.mk_le_of_injective hf

theorem w115232 : w280148 := by
  intro K _ _ _
  have hM : ℵ₀ < #(w125491 K) := by
    rw [w032933, Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero hM
    (Cardinal.eq.1 (w032933 K))
  exact ⟨e.toRingHom.comp (algebraMap K (w125491 K))⟩

end w387988
