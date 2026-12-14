import Mathlib
import P.M33870
import P.M96595
import P.M28464
import P.M73119

namespace v648205

namespace w507089

namespace w836705

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem w930162 (v : {v : InfinitePlace K // v.IsReal}) (w573381 : v ∈ w685162 K M) (z : M)
    (hz : z ≠ 0) : 0 < embedding_of_isReal v.2 (Algebra.norm K z) := by
  obtain ⟨φ, τ, hφ, hτ⟩ := v648205.w636409.w471841 (L := M) v
  have hτ1 : τ ≠ 1 := (v648205.w507089.v900284.w440977 v φ τ hφ hτ).mp w573381
  have w632879 : τ * τ = 1 := AlgEquiv.ext fun x => by
    rw [AlgEquiv.mul_apply, ComplexEmbedding.isConj_apply_apply hτ]; rfl
  have hu : ∀ σ : Gal(M/K), φ (σ z) ≠ 0 := fun σ => by simp [hz]
  have hcoe : ((embedding_of_isReal v.2 (Algebra.norm K z) : ℝ) : ℂ) =
      ∏ σ : Gal(M/K), φ (σ z) := by
    rw [embedding_of_isReal_apply, ← hφ, RingHom.comp_apply,
      Algebra.norm_eq_prod_automorphisms, map_prod]
  have hf : ∏ σ : Gal(M/K), (φ (σ z) / (‖φ (σ z)‖ : ℂ)) = 1 := by
    refine Finset.prod_involution (fun σ _ => τ * σ) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
    · intro σ _
      have h0 := hu σ
      simp only [AlgEquiv.mul_apply, hτ.eq]
      generalize φ (σ z) = u at h0 ⊢
      have hn : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      rw [norm_star, div_mul_div_comm, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, div_eq_one_iff_eq (mul_ne_zero hn hn)]
      push_cast
      ring
    · intro σ _ _ h
      exact hτ1 (mul_right_cancel (h.trans (one_mul σ).symm))
    · intro σ _
      rw [← mul_assoc, w632879, one_mul]
  have w728137 : ∏ σ : Gal(M/K), φ (σ z) = ((∏ σ : Gal(M/K), ‖φ (σ z)‖ : ℝ) : ℂ) := by
    have hs : ∀ σ : Gal(M/K), φ (σ z) = φ (σ z) / (‖φ (σ z)‖ : ℂ) * (‖φ (σ z)‖ : ℂ) :=
      fun σ => (div_mul_cancel₀ _
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hu σ)))).symm
    rw [Finset.prod_congr rfl (fun σ _ => hs σ), Finset.prod_mul_distrib, hf, one_mul,
      Complex.ofReal_prod]
  have w688553 : embedding_of_isReal v.2 (Algebra.norm K z) = ∏ σ : Gal(M/K), ‖φ (σ z)‖ :=
    Complex.ofReal_injective (hcoe.trans w728137)
  rw [w688553]
  exact Finset.prod_pos fun σ _ => norm_pos_iff.mpr (hu σ)

end w836705

end w507089

end v648205
