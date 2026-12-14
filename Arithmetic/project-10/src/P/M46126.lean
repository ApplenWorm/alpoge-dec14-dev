module
public import P.M62182

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane ModularGroup
open scoped MatrixGroups ModularForm ENNReal

theorem w110142 (g : ℍ → ℂ) (s : Set ℍ) :
    w570503 g s = ∫⁻ τ in s, ‖g τ‖ₑ ^ 2 ∂(volume.comap UpperHalfPlane.coe) := by
  have hμ : (volume : Measure ℂ).restrict (((↑) : ℍ → ℂ) '' s) =
      ((volume.comap UpperHalfPlane.coe).restrict s).map UpperHalfPlane.coe := by
    rw [← Measure.restrict_restrict_of_subset (Set.image_subset_range _ _),
      ← measurableEmbedding_coe.map_comap, measurableEmbedding_coe.restrict_map,
      Set.preimage_image_eq _ measurableEmbedding_coe.injective]
  rw [w570503, hμ, measurableEmbedding_coe.lintegral_map]
  simp only [ofComplex_apply]

private lemma w017932 (n : ℤ) : Measurable fun τ : ℍ => T ^ n • τ := by
  rw [← measurableEmbedding_coe.measurable_comp_iff]
  have h : (UpperHalfPlane.coe ∘ fun τ : ℍ => T ^ n • τ) = fun τ : ℍ => (τ : ℂ) + n :=
    funext fun τ => coe_T_zpow_smul_eq τ
  rw [h]
  exact measurable_coe.add_const _

private lemma w264487 (n : ℤ) :
    MeasurableEmbedding fun τ : ℍ => T ^ n • τ := by
  refine MeasurableEmbedding.of_measurable_inverse (g := fun τ : ℍ => T ^ (-n) • τ)
    (w017932 n) ?_ (w017932 (-n)) ?_
  · have : Set.range (fun τ : ℍ => T ^ n • τ) = Set.univ :=
      Set.range_eq_univ.2 fun σ => ⟨T ^ (-n) • σ, by simp [smul_smul]⟩
    rw [this]
    exact MeasurableSet.univ
  · intro τ
    simp [smul_smul]

private lemma w405930 (n : ℤ) :
    MeasurePreserving (fun τ : ℍ => T ^ n • τ) (volume.comap UpperHalfPlane.coe)
      (volume.comap UpperHalfPlane.coe) := by
  refine ⟨w017932 n, ?_⟩
  ext A hA
  rw [Measure.map_apply (w017932 n) hA, measurableEmbedding_coe.comap_apply,
    measurableEmbedding_coe.comap_apply]
  have w181343 : ((↑) : ℍ → ℂ) '' ((fun τ : ℍ => T ^ n • τ) ⁻¹' A) =
      (fun z : ℂ => z + n) ⁻¹' (((↑) : ℍ → ℂ) '' A) := by
    ext z
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨T ^ n • τ, hτ, coe_T_zpow_smul_eq τ⟩
    · rintro ⟨σ, hσ, hz⟩
      have w588651 : 0 < z.im := by
        have := σ.im_pos
        rw [← coe_im, hz] at this
        simpa using this
      refine ⟨⟨z, w588651⟩, ?_, rfl⟩
      show T ^ n • (⟨z, w588651⟩ : ℍ) ∈ A
      have heq : T ^ n • (⟨z, w588651⟩ : ℍ) = σ := by
        apply UpperHalfPlane.ext
        rw [coe_T_zpow_smul_eq, hz]
      rw [heq]
      exact hσ
  rw [w181343, measure_preimage_add_right]

private lemma w272394 (g : ℍ → ℂ) (hg : ∀ τ : ℍ, g (T • τ) = g τ) (n : ℤ) (τ : ℍ) :
    g (T ^ n • τ) = g τ := by
  induction n using Int.induction_on generalizing τ with
  | zero => simp
  | succ k ih => rw [zpow_add_one, mul_smul, ih, hg]
  | pred k ih =>
    rw [zpow_sub_one, mul_smul, ih, ← hg (T⁻¹ • τ), smul_inv_smul]

theorem w311293 (g : ℍ → ℂ) (hg : ∀ τ : ℍ, g (T • τ) = g τ) (n : ℤ) (s : Set ℍ) :
    w570503 g ((fun τ => T ^ n • τ) '' s) = w570503 g s := by
  rw [w110142, w110142,
    ← (w405930 n).setLIntegral_comp_emb (w264487 n)]
  simp only [w272394 g hg n]

end w387988
