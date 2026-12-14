import Mathlib
import P.M33870

namespace v648205

namespace w507089

open NumberField NumberField.InfinitePlace

open scoped ComplexOrder

private lemma w214701 {ι : Type} [Fintype ι] [DecidableEq ι] (c : ι → ι)
    (hc : ∀ i, c (c i) = i) (f : ι → ℂ) (hf : ∀ i, f (c i) = (starRingEnd ℂ) (f i))
    (h0 : ∀ i, f i ≠ 0) (hfix : ∀ i, c i = i → 0 < f i) : 0 < ∏ i, f i := by
  let e := Fintype.equivFin ι
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => c i = i) f]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter (fun i => ¬ c i = i))
    (fun i => e i < e (c i)) f]
  have hC : ∏ i ∈ (Finset.univ.filter (fun i => ¬ c i = i)).filter (fun i => ¬ e i < e (c i)), f i
      = ∏ i ∈ (Finset.univ.filter (fun i => ¬ c i = i)).filter (fun i => e i < e (c i)),
          f (c i) := by
    refine Finset.prod_nbij' c c ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      refine ⟨fun h => hi.1 (by rw [← h, hc]), ?_⟩
      rw [hc]
      have w713276 : e i ≠ e (c i) := fun h => hi.1 (e.injective h).symm
      exact lt_of_le_of_ne (not_lt.mp hi.2) (Ne.symm w713276)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      refine ⟨fun h => hi.1 (by rw [← h, hc]), ?_⟩
      rw [hc]
      exact not_lt.mpr hi.2.le
    · intro i _
      exact hc i
    · intro i _
      exact hc i
    · intro i _
      rw [hc]
  rw [hC, ← Finset.prod_mul_distrib]
  refine mul_pos (Finset.prod_pos fun i hi => ?_) (Finset.prod_pos fun i _ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hfix i hi
  · rw [hf, Complex.mul_conj']
    exact pow_pos (Complex.zero_lt_real.mpr (norm_pos_iff.mpr (h0 i))) 2

theorem w252781 {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] {x : E} (hx : x ≠ 0)
    (hpos : ∀ w : InfinitePlace E, ∀ hw : w.IsReal, 0 < embedding_of_isReal hw x)
    (v : InfinitePlace K) (w573381 : v.IsReal) : 0 < embedding_of_isReal w573381 (Algebra.norm K x) := by
  classical
  let _ : Algebra K ℂ := v.embedding.toAlgebra
  have w910205 : ComplexEmbedding.IsReal v.embedding := isReal_iff.mp w573381
  have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  have key := Algebra.norm_eq_prod_embeddings K ℂ x
  have hN : ((embedding_of_isReal w573381 (Algebra.norm K x) : ℝ) : ℂ) = ∏ σ : E →ₐ[K] ℂ, σ x := by
    rw [embedding_of_isReal_apply, ← key]
    rfl
  rw [← Complex.zero_lt_real, hN]
  let c : (E →ₐ[K] ℂ) → (E →ₐ[K] ℂ) := fun σ =>
    { (starRingEnd ℂ).comp σ.toRingHom with
      commutes' := fun a => by
        change (starRingEnd ℂ) (σ (algebraMap K E a)) = v.embedding a
        rw [σ.commutes]
        change (starRingEnd ℂ) (v.embedding a) = v.embedding a
        rw [← w910205.coe_embedding_apply, Complex.conj_ofReal] }
  have hcx : ∀ σ : E →ₐ[K] ℂ, ∀ y : E, c σ y = (starRingEnd ℂ) (σ y) := fun _ _ => rfl
  refine w214701 c (fun σ => ?_) (fun σ => σ x) ?_ ?_ ?_
  · ext y
    rw [hcx, hcx, Complex.conj_conj]
  · intro σ
    exact hcx σ x
  · intro σ
    exact (map_ne_zero σ).mpr hx
  · intro σ hσ
    have hφ : ComplexEmbedding.IsReal σ.toRingHom := by
      rw [ComplexEmbedding.isReal_iff]
      ext y
      rw [ComplexEmbedding.conjugate_coe_eq]
      exact (hcx σ y).symm.trans (by rw [hσ]; rfl)
    have hw : (mk σ.toRingHom).IsReal := isReal_mk_iff.mpr hφ
    have h := hpos _ hw
    rw [← Complex.zero_lt_real, embedding_of_isReal_apply, embedding_mk_eq_of_isReal hφ] at h
    exact h

end w507089

end v648205
