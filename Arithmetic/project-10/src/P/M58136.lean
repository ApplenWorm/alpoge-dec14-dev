module
public import P.M84017
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.Algebra.Hom.Rat

@[expose] public section

noncomputable section
namespace w439130.V.w564828.v879065.w115899
open Polynomial

theorem w004392 {𝒮 : w192698} (X : w156643 𝒮) {L : Type} [Field L] (j : 𝒮.𝔸.L →+* L)
    (x : L) (g : 𝒮.𝔸.L[X]) (hg : g.Monic) (hx : g.eval₂ j x = 0) (hc : ∀ n, g.coeff n ∈ X.ι.fieldRange) :
    ∃ q : X.K[X], q.Monic ∧ q.eval₂ (j.comp X.ι) x = 0 := by
  have hl : g ∈ Polynomial.lifts X.ι :=
    (Polynomial.lifts_iff_coeff_lifts g).2 fun n => RingHom.mem_fieldRange.1 (hc n)
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hg
  exact ⟨q, hqm, by rw [← hx, ← hq, Polynomial.eval₂_map]⟩

end w439130.V.w564828.v879065.w115899

namespace w439130.V.w564828.v879065

theorem w403332 : w115899 := by
  intro dual ext w793227 𝒮 L _ _ j K₀ _ _ ι hfg halg
  classical
  obtain ⟨t, ht⟩ := hfg
  choose g hgm hg using halg
  let y : Finset 𝒮.𝔸.L := t.biUnion fun x => (g (ι x)).support.image (g (ι x)).coeff
  obtain ⟨X, hX⟩ := (w793227 𝒮).1 y
  let : Algebra X.K L := (j.comp X.ι).toAlgebra
  have hint : ∀ x ∈ t, IsIntegral X.K (ι x) := by
    intro x hx
    obtain ⟨q, hqm, hq⟩ := w115899.w004392 X j (ι x) (g (ι x)) (hgm _) (hg _) fun n => by
      by_cases hn : n ∈ (g (ι x)).support
      · rw [hX]
        exact Subfield.subset_closure
          (Or.inr (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_image_of_mem _ hn⟩))
      · rw [Polynomial.notMem_support_iff.1 hn]
        exact zero_mem _
    exact ⟨q, hqm, hq⟩
  let K₁ : IntermediateField X.K L := IntermediateField.adjoin X.K (ι '' (t : Set K₀))
  have w695741 : Algebra.IsAlgebraic X.K K₁ :=
    IntermediateField.isAlgebraic_adjoin (by rintro _ ⟨x, hx, rfl⟩; exact hint x hx)
  have hmem : ∀ x, ι x ∈ K₁ := by
    intro x
    have hx : x ∈ IntermediateField.adjoin ℚ (t : Set K₀) := by rw [ht]; trivial
    have hle : (IntermediateField.adjoin ℚ (t : Set K₀)).toSubfield ≤ K₁.toSubfield.comap ι := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro z (⟨q, rfl⟩ | hz)
      · change ι (algebraMap ℚ K₀ q) ∈ K₁
        rw [← RingHom.comp_apply, eq_ratCast]
        exact SubfieldClass.ratCast_mem K₁ q
      · exact IntermediateField.subset_adjoin X.K _ ⟨z, hz, rfl⟩
    exact hle hx
  let T₁ : Fin X.s → K₁ := algebraMap X.K K₁ ∘ X.T
  have hb₀ : IsTranscendenceBasis X.κ T₁ := X.basis.algebraMap_comp
  let κ₁ : IntermediateField ℚ K₁ := X.κ.map (algebraMap X.K K₁).toRatAlgHom
  have hκ₁ : ∀ x ∈ X.κ, algebraMap X.K K₁ x ∈ κ₁ := fun x hx => ⟨x, hx, rfl⟩
  let φ : X.κ →+* κ₁ :=
    ((algebraMap X.K K₁).comp (algebraMap X.κ X.K)).codRestrict κ₁ fun x => hκ₁ x x.2
  let : Algebra X.κ κ₁ := φ.toAlgebra
  have : IsScalarTower X.κ κ₁ K₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul X.κ κ₁ := (faithfulSMul_iff_algebraMap_injective _ _).2 φ.injective
  have : Algebra.IsIntegral X.κ κ₁ := by
    refine ⟨fun z => ?_⟩
    obtain ⟨x, hx, hxz⟩ := z.2
    have : φ ⟨x, hx⟩ = z := Subtype.ext hxz
    rw [← this]
    exact isIntegral_algebraMap
  have hb₁ : IsTranscendenceBasis κ₁ T₁ := (Algebra.IsIntegral.isTranscendenceBasis_iff X.κ κ₁).1 hb₀
  obtain ⟨D, w675665, w296089⟩ := dual K₁ κ₁ X.s T₁ hb₁
  have w855606 : ∀ a f, D a (algebraMap X.K K₁ f) = algebraMap X.K K₁ (X.D a f) := by
    intro a
    have h0 := ext X.K X.κ K₁ (Fin X.s) X.T X.basis
      ((D a).compAlgebraMap X.K - (Algebra.linearMap X.K K₁).compDer (X.D a)) (fun x hx => by
        simp [X.vertical a x hx, w675665 a _ (hκ₁ x hx)]) fun b => by
        have := w296089 a b
        simp only [T₁, Function.comp_apply] at this
        simp [this, X.dual, apply_ite (algebraMap X.K K₁)]
    intro f
    have := congrArg (fun d : Derivation ℚ X.K K₁ => d f) h0
    simpa [sub_eq_zero] using this
  refine ⟨X, K₁, inferInstance, inferInstance, inferInstance,
    { κ := X.κ, T := X.T, basis := X.basis, w363672 := w695741, D := D,
      vertical := fun a x hx => w675665 a _ (hκ₁ x hx), dual := w296089 },
    ι.codRestrict K₁ hmem, algebraMap K₁ L, rfl, ?_, ?_, w855606⟩
  · ext x
    rfl
  · ext x
    rfl

end w439130.V.w564828.v879065
