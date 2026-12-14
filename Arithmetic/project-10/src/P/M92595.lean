module
public import P.M62182

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma w981941 (p : ℂ → Prop) :
    ((↑) : ℍ → ℂ) '' {τ : ℍ | p τ} = {z : ℂ | 0 < z.im ∧ p z} := by
  ext z
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨τ.im_pos, hτ⟩
  · rintro ⟨hz, hp⟩
    exact ⟨⟨z, hz⟩, hp, rfl⟩

theorem w416060 (h Y : ℝ) :
    MeasurableSet (((↑) : ℍ → ℂ) '' v815277 h Y) := by
  have e := w981941 (fun z : ℂ ↦ 0 ≤ z.re ∧ z.re < h ∧ Y ≤ z.im)
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at e
  rw [v815277, e]
  refine (measurableSet_lt measurable_const Complex.continuous_im.measurable).inter
    ((measurableSet_le measurable_const Complex.continuous_re.measurable).inter
      ((measurableSet_lt Complex.continuous_re.measurable measurable_const).inter
        (measurableSet_le measurable_const Complex.continuous_im.measurable)))

theorem w257200 : MeasurableSet (((↑) : ℍ → ℂ) '' ModularGroup.fd) := by
  have e := w981941 (fun z : ℂ ↦ 1 ≤ Complex.normSq z ∧ |z.re| ≤ 1 / 2)
  simp only [UpperHalfPlane.coe_re] at e
  rw [ModularGroup.fd, e]
  refine (measurableSet_lt measurable_const Complex.continuous_im.measurable).inter
    ((measurableSet_le measurable_const Complex.continuous_normSq.measurable).inter
      (measurableSet_le (continuous_abs.comp Complex.continuous_re).measurable measurable_const))

theorem w829408 (g : ℍ → ℂ) {s t : Set ℍ} (hst : s ⊆ t) : w570503 g s ≤ w570503 g t :=
  lintegral_mono_set (Set.image_mono hst)

theorem w371420 (g : ℍ → ℂ) (s t : Set ℍ) :
    w570503 g (s ∪ t) ≤ w570503 g s + w570503 g t := by
  unfold w570503
  rw [Set.image_union]
  exact lintegral_union_le _ _ _

theorem w106645 (Y : ℝ) :
    ModularGroup.fd ∩ {τ | Y ≤ τ.im} ⊆
      v815277 1 Y ∪ (fun τ ↦ ModularGroup.T⁻¹ • τ) '' v815277 1 Y := by
  rintro τ ⟨⟨-, w795422⟩, (hY : Y ≤ τ.im)⟩
  rw [abs_le] at w795422
  rcases le_or_gt 0 τ.re with h0 | h0
  · exact Or.inl ⟨h0, by linarith, hY⟩
  · refine Or.inr ⟨ModularGroup.T • τ, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩ <;>
        simp only [ModularGroup.re_T_smul, ModularGroup.im_T_smul] <;> linarith
    · simp only [inv_smul_smul]

theorem w429767 : ModularGroup.fd ⊆ {τ | 1 / 2 ≤ τ.im} := by
  intro τ hτ
  have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
  have hpos := τ.im_pos
  show 1 / 2 ≤ τ.im
  nlinarith

theorem w755322 : v815277 1 1 ⊆ ModularGroup.fd ∪ (fun τ ↦ ModularGroup.T • τ) '' ModularGroup.fd := by
  rintro τ ⟨h0, h1, w588651⟩
  rcases le_or_gt τ.re (1 / 2) with hh | hh
  · refine Or.inl ⟨?_, ?_⟩
    · rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
      nlinarith
    · rw [abs_le]
      constructor <;> linarith
  · refine Or.inr ⟨ModularGroup.T⁻¹ • τ, ⟨?_, ?_⟩, ?_⟩
    · rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
        ModularGroup.re_T_inv_smul, ModularGroup.im_T_inv_smul]
      nlinarith
    · rw [ModularGroup.re_T_inv_smul, abs_le]
      constructor <;> linarith
    · simp only [smul_inv_smul]

end w387988
