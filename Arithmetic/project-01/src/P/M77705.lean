import P.M82975

noncomputable section

open Module NumberField
open scoped ComplexConjugate

namespace w341306

lemma w682172.v159054 (L : Type) [Field L] [NumberField L] (x : L) : ((Algebra.trace ℚ L x : ℚ) : ℂ) = ∑ σ : L →+* ℂ, σ x := by
  have h := trace_eq_sum_embeddings ℂ (K := ℚ) (L := L) (x := x)
  rw [eq_ratCast] at h
  rw [h]
  exact (Fintype.sum_equiv (RingHom.equivRatAlgHom L ℂ) _ _ fun σ => rfl).symm

lemma w682172.v029958 {L J : Type} [Field L] [NumberField L] [Fintype J] (b : J → L) (y : L) (A : ℝ)
    (h : ∀ (z : L) (B : ℝ), (∀ ι : L →+* ℂ, ‖ι z‖ ≤ B) → |(Algebra.trace ℚ L (z * y) : ℝ)| ≤ A * B) (a : J → ℝ) :
    ‖∑ σ : L →+* ℂ, (∑ i, (a i : ℂ) * σ (b i)) * σ y‖ ≤ A * ‖fun σ : L →+* ℂ => ∑ i, (a i : ℂ) * σ (b i)‖ := by
  have hd : DenseRange (Pi.map fun (_ : J) (q : ℚ) => (q : ℝ)) := DenseRange.piMap fun _ => Rat.denseRange_cast
  refine hd.induction_on a (isClosed_le (by fun_prop) (by fun_prop)) fun q => ?_
  have h1 : ∀ σ : L →+* ℂ, ∑ i, ((Pi.map (fun (_ : J) (q : ℚ) => (q : ℝ)) q i : ℝ) : ℂ) * σ (b i) =
      σ (∑ i, (q i : L) * b i) := fun σ => by simp
  simp only [h1, ← map_mul]
  rw [← w682172.v159054, Complex.norm_ratCast]
  exact h _ _ fun ι => norm_le_pi_norm (fun σ : L →+* ℂ => σ (∑ i, (q i : L) * b i)) ι

lemma w682172.v044035 (L : Type) [Field L] [NumberField L] (y : L) (A : ℝ)
    (h : ∀ (z : L) (B : ℝ), (∀ ι : L →+* ℂ, ‖ι z‖ ≤ B) → |(Algebra.trace ℚ L (z * y) : ℝ)| ≤ A * B) (ι : L →+* ℂ) :
    ‖ι y‖ ≤ 2 * A := by
  classical
  have hA : 0 ≤ A := by simpa using h 0 1 (by simp)
  obtain ⟨w, hw, hy⟩ : ∃ w : (L →+* ℂ) → ℂ, (∀ σ, ‖w σ‖ ≤ 1) ∧ ∑ σ, w σ * σ y = ι y := by
    refine ⟨Pi.single ι 1, fun σ => ?_, by simp [Pi.single_apply]⟩
    rw [Pi.single_apply]
    split_ifs <;> simp
  obtain ⟨c, hc⟩ : ∃ c : Free.ChooseBasisIndex ℤ (𝓞 L) → ℂ, ∀ σ : L →+* ℂ, ∑ i, c i * σ (integralBasis L i) = w σ := by
    refine ⟨(canonicalEmbedding.latticeBasis L).repr w, fun σ => ?_⟩
    have h1 := congrFun ((canonicalEmbedding.latticeBasis L).sum_repr w) σ
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, canonicalEmbedding.latticeBasis_apply,
      canonicalEmbedding.apply_at] using h1
  have hc' : ∀ σ : L →+* ℂ, ∑ i, conj (c i) * σ (integralBasis L i) = conj (w (ComplexEmbedding.conjugate σ)) :=
    fun σ => by
      rw [← hc, map_sum]
      simp only [map_mul, ComplexEmbedding.conjugate_coe_eq, Complex.conj_conj]
  have w795422 : ‖fun σ : L →+* ℂ => ∑ i, ((c i).re : ℂ) * σ (integralBasis L i)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun σ => by
      have h1 : ∑ i, ((c i).re : ℂ) * σ (integralBasis L i) = (w σ + conj (w (ComplexEmbedding.conjugate σ))) / 2 := by
        rw [← hc σ, ← hc' σ, ← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.re_eq_add_conj]
        ring
      have h2 := norm_add_le (w σ) (conj (w (ComplexEmbedding.conjugate σ)))
      rw [Complex.norm_conj] at h2
      rw [h1, norm_div, Complex.norm_two]
      linarith [hw σ, hw (ComplexEmbedding.conjugate σ)]
  have w588651 : ‖fun σ : L →+* ℂ => ∑ i, ((c i).im : ℂ) * σ (integralBasis L i)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun σ => by
      have h1 : ∑ i, ((c i).im : ℂ) * σ (integralBasis L i) =
          (w σ - conj (w (ComplexEmbedding.conjugate σ))) / (2 * Complex.I) := by
        rw [← hc σ, ← hc' σ, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.im_eq_sub_conj]
        ring
      have h2 := norm_sub_le (w σ) (conj (w (ComplexEmbedding.conjugate σ)))
      rw [Complex.norm_conj] at h2
      rw [h1, norm_div, norm_mul, Complex.norm_two, Complex.norm_I, mul_one]
      linarith [hw σ, hw (ComplexEmbedding.conjugate σ)]
  have h1 := (w682172.v029958 (integralBasis L) y A h fun i => (c i).re).trans (mul_le_of_le_one_right hA w795422)
  have h2 := (w682172.v029958 (integralBasis L) y A h fun i => (c i).im).trans (mul_le_of_le_one_right hA w588651)
  have h3 : ι y = ∑ σ : L →+* ℂ, (∑ i, ((c i).re : ℂ) * σ (integralBasis L i)) * σ y +
      Complex.I * ∑ σ : L →+* ℂ, (∑ i, ((c i).im : ℂ) * σ (integralBasis L i)) * σ y := by
    rw [← hy, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← hc σ, ← mul_assoc, ← add_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← Complex.re_add_im (c i)]
    ring
  rw [h3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  linarith

theorem w422564 : w510727 := fun L _ _ y A h ι => w682172.v044035 L y A h ι

end w341306
