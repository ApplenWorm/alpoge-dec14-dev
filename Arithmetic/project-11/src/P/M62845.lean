import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.Discriminant
import P.M34463

section

noncomputable section

namespace w403962.w960799

open NumberField Module

private theorem w548307 (F : Type) [Field F] [NumberField F] :
    mixedEmbedding.minkowskiBound F 1 ≤
      ((NNReal.sqrt ‖discr F‖₊ * 2 ^ finrank ℚ F : NNReal) : ENNReal) := by
  rw [mixedEmbedding.minkowskiBound,
    mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis, Units.val_one,
    FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one, one_mul,
    mixedEmbedding.finrank, mixedEmbedding.volume_fundamentalDomain_latticeBasis,
    ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
  gcongr
  exact mul_le_of_le_one_left (by simp) (pow_le_one₀ (by simp) (by simp))

theorem w989880 (F : Type) [Field F] [NumberField F] :
    ∃ θ : 𝓞 F, IntermediateField.adjoin ℚ {(θ : F)} = ⊤ ∧
      house (θ : F) ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 2 := by
  set B : NNReal := NNReal.sqrt ‖discr F‖₊ * 2 ^ finrank ℚ F + 1
  have hB : (B : ℝ) = Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 1 := by
    simp [B, Int.norm_eq_abs]
  have hlt : mixedEmbedding.minkowskiBound F 1 < B :=
    (w548307 F).trans_lt (ENNReal.coe_lt_coe.2 (lt_add_one _))
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  obtain ⟨θ, hθ, hw⟩ : ∃ θ : 𝓞 F, IntermediateField.adjoin ℚ {(θ : F)} = ⊤ ∧
      ∀ w : InfinitePlace F, w (θ : F) < B + 1 := by
    rcases w₀.isReal_or_isComplex with h | h
    · obtain ⟨θ, hθ, hw⟩ := mixedEmbedding.exists_primitive_element_lt_of_isReal F h (B := B)
        (hlt.trans_le (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2
          (mixedEmbedding.one_le_convexBodyLTFactor F))))
      refine ⟨θ, hθ, fun w ↦ (hw w).trans_le ?_⟩
      exact_mod_cast max_le (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_left B.2)
    · obtain ⟨θ, hθ, hw⟩ := mixedEmbedding.exists_primitive_element_lt_of_isComplex F h (B := B)
        (hlt.trans_le (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2
          (mixedEmbedding.one_le_convexBodyLT'Factor F))))
      refine ⟨θ, hθ, fun w ↦ (hw w).trans_le (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)⟩
      nlinarith [NNReal.coe_nonneg B]
  refine ⟨θ, hθ, ?_⟩
  have := w960799.w549901 (θ : F) (B + 1) (by positivity)
    fun w ↦ (hw w).le
  linarith

theorem w825422 {F : Type} [Field F] [NumberField F] (θ : F)
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) : ∃ pb : PowerBasis ℚ F, pb.gen = θ :=
  ⟨(IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral θ)).map
    ((IntermediateField.equivOfEq hθ).trans IntermediateField.topEquiv), by simp⟩

theorem w320863 {F : Type} [Field F] [NumberField F]
    (pb : PowerBasis ℚ F) (hint : IsIntegral ℤ pb.gen) :
    ∃ n : ℤ, (n : ℚ) = Algebra.discr ℚ pb.basis := by
  have : IsIntegral ℤ (Algebra.discr ℚ pb.basis) :=
    Algebra.discr_isIntegral ℚ fun i ↦ by rw [PowerBasis.coe_basis]; exact hint.pow _
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact ⟨n, by simpa using hn⟩

theorem w119240 {F : Type} [Field F] [NumberField F] (pb : PowerBasis ℚ F)
    (n : ℤ) (hn : (n : ℚ) = Algebra.discr ℚ pb.basis) (H : ℝ) (hH : 1 ≤ H)
    (hh : house pb.gen ≤ H) : |(n : ℝ)| ≤ (2 * H) ^ (2 * (pb.dim * pb.dim)) := by
  let e : Fin pb.dim ≃ (F →ₐ[ℚ] ℂ) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, w960799.w497620, pb.finrank])
  have hconj (i : Fin pb.dim) : ‖e i pb.gen‖ ≤ H :=
    (norm_embedding_le_house pb.gen (e i : F →+* ℂ)).trans hh
  have hdiff (i j : Fin pb.dim) : ‖(e j pb.gen - e i pb.gen) ^ 2‖ ≤ (2 * H) ^ 2 := by
    rw [norm_pow]
    gcongr
    linarith [norm_sub_le (e j pb.gen) (e i pb.gen), hconj i, hconj j]
  have hC : 1 ≤ (2 * H) ^ 2 := one_le_pow₀ (by linarith)
  calc |(n : ℝ)|
    _ = ‖algebraMap ℚ ℂ (Algebra.discr ℚ pb.basis)‖ := by
      rw [← hn]
      simp
    _ = ∏ i : Fin pb.dim, ∏ j ∈ Finset.Ioi i, ‖(e j pb.gen - e i pb.gen) ^ 2‖ := by
      rw [Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e]
      simp only [norm_prod]
    _ ≤ ∏ i : Fin pb.dim, ∏ _j ∈ Finset.Ioi i, (2 * H) ^ 2 := by
      gcongr with i _ j _
      exact hdiff i j
    _ ≤ ∏ _i : Fin pb.dim, ((2 * H) ^ 2) ^ pb.dim := by
      gcongr with i
      rw [Finset.prod_const]
      exact pow_le_pow_right₀ hC ((Finset.card_le_univ _).trans (by simp))
    _ = (2 * H) ^ (2 * (pb.dim * pb.dim)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul]

end w403962.w960799
