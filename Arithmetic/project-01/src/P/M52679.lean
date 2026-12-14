module
public import P.M38771
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

private theorem w516814 {F : Type*} [Field F] [Algebra F ℂ] {ι : Type*}
    {v : ι → ℂ} (w573381 : IsTranscendenceBasis F v)
    (τ : MvPolynomial ι F ≃+* MvPolynomial ι F) :
    ∃ φ : ℂ ≃+* ℂ, ∀ p, φ (aeval v p) = aeval v (τ p) := by
  let S := Algebra.adjoin F (Set.range v)
  have : IsAlgClosure S ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis v w573381
  let e : S ≃+* S :=
    w573381.1.aevalEquiv.symm.toRingEquiv.trans (τ.trans w573381.1.aevalEquiv.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e, fun p => ?_⟩
  rw [← w573381.1.algebraMap_aevalEquiv, IsAlgClosure.equivOfEquiv_algebraMap,
    ← w573381.1.algebraMap_aevalEquiv]
  simp [e]

private theorem w444333 {K : Type*} [Field K] [CharZero K]
    [Algebra K ℂ] {x : ℂ} (hx : IsAlgebraic K x)
    (hxK : x ∉ Set.range (algebraMap K ℂ)) :
    ∃ φ : ℂ ≃+* ℂ, (∀ a, φ (algebraMap K ℂ a) = algebraMap K ℂ a) ∧ φ x ≠ x := by
  let A := algebraicClosure K ℂ
  let y : A := ⟨x, mem_algebraicClosure_iff.mpr hx⟩
  have hsep : IsSeparable K y := Algebra.IsSeparable.isSeparable K y
  have w217862 : ((minpoly K y).map (algebraMap K A)).Splits := Normal.splits inferInstance y
  have w275887 : y ∉ (⊥ : Subalgebra K A) := by
    rintro ⟨a, ha⟩
    exact hxK ⟨a, congrArg Subtype.val ha⟩
  obtain ⟨z, w713276, hz⟩ := (notMem_iff_exists_ne_and_isConjRoot hsep w217862).mp w275887
  obtain ⟨σ, hσ⟩ := hz.symm.exists_algEquiv
  obtain ⟨ι, v, w573381⟩ := exists_isTranscendenceBasis' A ℂ
  obtain ⟨φ, hφ⟩ := w516814 w573381 (MvPolynomial.mapEquiv ι σ.toRingEquiv)
  have hA : ∀ a : A, φ a = σ a := fun a => by simpa using hφ (C a)
  refine ⟨φ, fun a => ?_, ?_⟩
  · have := hA (algebraMap K A a)
    simpa using this
  · have := hA y
    rw [hσ] at this
    exact fun h => w713276 (Subtype.ext (h.symm.trans this))

private theorem w383376 {K : Type*} [Field K] [Algebra K ℂ]
    {x : ℂ} (hx : Transcendental K x) :
    ∃ φ : ℂ ≃+* ℂ, (∀ a, φ (algebraMap K ℂ a) = algebraMap K ℂ a) ∧ φ x ≠ x := by
  have hind : AlgebraicIndepOn K id {x} := algebraicIndependent_unique_type_iff.mpr hx
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset hind
  let j₀ : t := ⟨x, hst rfl⟩
  let f : t → MvPolynomial t K := fun j => if j = j₀ then X j + 1 else X j
  let g : t → MvPolynomial t K := fun j => if j = j₀ then X j - 1 else X j
  let τ : MvPolynomial t K ≃ₐ[K] MvPolynomial t K := AlgEquiv.ofAlgHom (aeval f) (aeval g)
    (by ext j : 1; by_cases h : j = j₀ <;> simp [f, g, h])
    (by ext j : 1; by_cases h : j = j₀ <;> simp [f, g, h])
  obtain ⟨φ, hφ⟩ := w516814 ht τ.toRingEquiv
  refine ⟨φ, fun a => ?_, ?_⟩
  · have h := hφ (algebraMap K (MvPolynomial t K) a)
    have hc : τ.toRingEquiv (algebraMap K (MvPolynomial t K) a) =
        algebraMap K (MvPolynomial t K) a := τ.commutes a
    rw [hc] at h
    simpa using h
  · have h := hφ (X j₀)
    simp [τ, f, j₀] at h
    rw [h]
    simp

theorem w773423 : w155914 := by
  intro L _ _ i x hx
  let : Algebra L ℂ := i.toAlgebra
  by_contra hxL
  obtain ⟨φ, hφ, w713276⟩ :
      ∃ φ : ℂ ≃+* ℂ, (∀ a, φ (algebraMap L ℂ a) = algebraMap L ℂ a) ∧ φ x ≠ x := by
    by_cases halg : IsAlgebraic L x
    · exact w444333 halg hxL
    · exact w383376 halg
  exact w713276 (hx φ hφ)

end w439130.w611278
