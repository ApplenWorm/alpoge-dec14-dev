import Mathlib
import P.M33870
import P.M96595

namespace v648205

namespace w507089

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem w502000 {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R S) (m : Ideal R) (a : S)
    (h1 : a - 1 ∈ m.map (algebraMap R S)) : Algebra.norm R a - 1 ∈ m := by
  have w023342 : ∀ t ∈ m.map (algebraMap R S), ∀ y : S, ∀ i, b.repr (t * y) i ∈ m := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, hr, rfl⟩ := hx
      intro y i
      rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact m.mul_mem_right _ hr
    | zero => intro y i; simp
    | add x z _ _ hx hz =>
      intro y i
      rw [add_mul, map_add, Finsupp.add_apply]
      exact m.add_mem (hx y i) (hz y i)
    | smul s x _ hx =>
      intro y i
      rw [smul_eq_mul, mul_comm s x, mul_assoc]
      exact hx (s * y) i
  have hA : ∀ i j, Algebra.leftMulMatrix b (a - 1) i j ∈ m := fun i j => by
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    exact w023342 _ h1 _ _
  have hM : (Ideal.Quotient.mk m).mapMatrix (Algebra.leftMulMatrix b a) = 1 := by
    ext i j
    have h := hA i j
    rw [map_sub, map_one, Matrix.sub_apply, ← Ideal.Quotient.eq] at h
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, h, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [← Ideal.Quotient.eq, Algebra.norm_eq_matrix_det b, RingHom.map_det, hM, Matrix.det_one,
    map_one]

private theorem w620052 {K E : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Algebra K E] (v : InfinitePlace K) (w573381 : v.IsReal) (x : E) (hx : x ≠ 0)
    (hpos : ∀ w : InfinitePlace E, ∀ hw : w.IsReal, 0 < embedding_of_isReal hw x) :
    0 < embedding_of_isReal w573381 (Algebra.norm K x) := by
  let _ : Algebra K ℂ := v.embedding.toAlgebra
  have w012822 : ∀ r : K, (starRingEnd ℂ) (v.embedding r) = v.embedding r := fun r => by
    rw [← ComplexEmbedding.conjugate_coe_eq, ComplexEmbedding.isReal_iff.mp (isReal_iff.mp w573381)]
  let c : (E →ₐ[K] ℂ) → (E →ₐ[K] ℂ) := fun σ =>
    { (starRingEnd ℂ).comp (σ : E →+* ℂ) with
      commutes' := fun r => by
        change (starRingEnd ℂ) (σ (algebraMap K E r)) = algebraMap K ℂ r
        rw [σ.commutes, RingHom.algebraMap_toAlgebra, w012822] }
  have hc : ∀ σ y, c σ y = (starRingEnd ℂ) (σ y) := fun _ _ => rfl
  have hu : ∀ σ : E →ₐ[K] ℂ, σ x ≠ 0 := fun σ => by simp [hx]
  have hcoe : ((embedding_of_isReal w573381 (Algebra.norm K x) : ℝ) : ℂ) = ∏ σ : E →ₐ[K] ℂ, σ x := by
    rw [embedding_of_isReal_apply, ← Algebra.norm_eq_prod_embeddings, RingHom.algebraMap_toAlgebra]
  have hf : ∏ σ : E →ₐ[K] ℂ, (σ x / (‖σ x‖ : ℂ)) = 1 := by
    refine Finset.prod_involution (fun σ _ => c σ) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
    · intro σ _
      have h0 := hu σ
      rw [hc]
      generalize σ x = u at h0 ⊢
      have hn : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      rw [Complex.norm_conj, div_mul_div_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, div_eq_one_iff_eq (mul_ne_zero hn hn)]
      push_cast
      ring
    · intro σ _ w713276 hfix
      apply w713276
      have hr : ComplexEmbedding.IsReal (σ : E →+* ℂ) := ComplexEmbedding.isReal_iff.mpr
        (RingHom.ext fun y => by
          rw [ComplexEmbedding.conjugate_coe_eq]
          exact (hc σ y).symm.trans (congrArg (fun τ : E →ₐ[K] ℂ => τ y) hfix))
      have hw : (InfinitePlace.mk (σ : E →+* ℂ)).IsReal := ⟨_, hr, rfl⟩
      have hp := hpos _ hw
      have he : ((embedding_of_isReal hw x : ℝ) : ℂ) = σ x := by
        rw [embedding_of_isReal_apply, embedding_mk_eq_of_isReal hr]
        rfl
      rw [← he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
      exact div_self (Complex.ofReal_ne_zero.mpr hp.ne')
    · intro σ _
      ext y
      rw [hc, hc, Complex.conj_conj]
  have w728137 : ∏ σ : E →ₐ[K] ℂ, σ x = ((∏ σ : E →ₐ[K] ℂ, ‖σ x‖ : ℝ) : ℂ) := by
    have hs : ∀ σ : E →ₐ[K] ℂ, σ x = σ x / (‖σ x‖ : ℂ) * (‖σ x‖ : ℂ) :=
      fun σ => (div_mul_cancel₀ _
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hu σ)))).symm
    rw [Finset.prod_congr rfl (fun σ _ => hs σ), Finset.prod_mul_distrib, hf, one_mul,
      Complex.ofReal_prod]
  have w688553 : embedding_of_isReal w573381 (Algebra.norm K x) = ∏ σ : E →ₐ[K] ℂ, ‖σ x‖ :=
    Complex.ofReal_injective (hcoe.trans w728137)
  rw [w688553]
  exact Finset.prod_pos fun σ _ => norm_pos_iff.mpr (hu σ)

theorem w611549 {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (m : Ideal (𝓞 K)) {a : 𝓞 E} (ha : a ≠ 0)
    (h1 : a - 1 ∈ m.map (algebraMap (𝓞 K) (𝓞 E)))
    (hpos : ∀ w : InfinitePlace E, ∀ hw : w.IsReal, 0 < embedding_of_isReal hw (a : E)) :
    Algebra.norm (𝓞 K) a ≠ 0 ∧ Algebra.norm (𝓞 K) a - 1 ∈ m ∧
      ∀ v : InfinitePlace K, ∀ w573381 : v.IsReal,
        0 < embedding_of_isReal w573381 ((Algebra.norm (𝓞 K) a : 𝓞 K) : K) := by
  classical
  by_cases hb : ∃ s : Finset (𝓞 E), Nonempty (Module.Basis s (𝓞 K) (𝓞 E))
  swap
  · rw [Algebra.norm_eq_one_of_not_exists_basis _ hb]
    refine ⟨one_ne_zero, by simp, fun v w573381 => ?_⟩
    simp
  obtain ⟨s, ⟨b⟩⟩ := hb
  have : Module.Free (𝓞 K) (𝓞 E) := Module.Free.of_basis b
  have : Module.Finite (𝓞 K) (𝓞 E) := Module.Finite.of_basis b
  have hcoe : ((Algebra.norm (𝓞 K) a : 𝓞 K) : K) = Algebra.norm K (a : E) := by
    rw [← Algebra.intNorm_eq_norm]
    exact Algebra.algebraMap_intNorm (L := E) a
  refine ⟨Algebra.norm_ne_zero_iff.mpr ha, w502000 b m a h1, fun v w573381 => ?_⟩
  rw [hcoe]
  exact w620052 v w573381 (a : E) (by simpa using ha) hpos

end

end w507089

end v648205
