import Mathlib
import P.M33870
import P.M20871
import P.M71685

namespace v648205
namespace w636409

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem w471841 (v : {v : InfinitePlace K // v.IsReal}) :
    ∃ (φ : L →+* ℂ) (τ : Gal(L/K)),
      φ.comp (algebraMap K L) = v.1.embedding ∧ ComplexEmbedding.IsConj φ τ := by
  let w155750 : K →+* ℂ := v.1.embedding
  have h1 : (ComplexEmbedding.lift L w155750).comp (algebraMap K L) = w155750 :=
    ComplexEmbedding.lift_comp_algebraMap L w155750
  have w688553 : ComplexEmbedding.conjugate w155750 = w155750 :=
    ComplexEmbedding.isReal_iff.mp (isReal_iff.mp v.2)
  have h2 : (ComplexEmbedding.conjugate (ComplexEmbedding.lift L w155750)).comp (algebraMap K L) =
      (ComplexEmbedding.lift L w155750).comp (algebraMap K L) := by
    rw [ComplexEmbedding.conjugate_comp, h1, w688553]
  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := K)
    (ComplexEmbedding.lift L w155750) (ComplexEmbedding.conjugate (ComplexEmbedding.lift L w155750)) h2.symm
  exact ⟨ComplexEmbedding.lift L w155750, σ.symm, h1, hσ.symm⟩

theorem w052583 (hr : w590000) (ψ : Gal(L/K) →* ℂˣ)
    (v : {v : InfinitePlace K // v.IsReal}) (φ : L →+* ℂ) (τ : Gal(L/K))
    (hφ : φ.comp (algebraMap K L) = v.1.embedding) (hτ : ComplexEmbedding.IsConj φ τ) :
    v ∈ (w043416 hr ψ).w340140 ↔ ψ τ ≠ 1 := by
  unfold w043416
  exact (hr K L ψ).choose_spec.2 v φ τ hφ hτ

theorem w008953 (hr : w590000) :
    (w043416 (K := K) (L := L) hr 1).w340140 = ∅ := by
  ext v
  simp only [Finset.notMem_empty, iff_false]
  obtain ⟨φ, τ, hφ, hτ⟩ := w471841 (L := L) v
  rw [w052583 hr 1 v φ τ hφ hτ]
  simp

end

end w636409
end v648205
