module

public import P.M71245
public import P.M92721
public import P.M18027
public import P.M95334
public import P.M74018
public import P.M80302
public import P.M46088
public import P.M39691

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w497097.w395860 (hH : w883580.Field.v690086.w416668 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∀ (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'), R.w903134 X w698149 →
    let δ : ℝ := (w231743.x * (1 + v384309 R.w120706 R.supp))⁻¹
    ∃ yp w989778 y2 : w231743.w.W.M.F,
      (w231743.w.IsRat yp (R.Z ^ 20) (w231743.D + w231743.I * w231743.h) ∧ w225675 (w962033 yp) ≤ δ ∧
        dist yp (R.w654339 X) ≤ w231743.x ^ (-11 : ℝ) * Real.sqrt (w231743.x * w231743.I) * Real.log w231743.x) ∧
      (w231743.w.IsRat w989778 (R.Z ^ 20) (w231743.h / w231743.x) ∧ w225675 (w962033 w989778) ≤ δ ∧ dist w989778 (R.w350316 X w698149) ≤ (R.sc'.T)⁻¹) ∧
      (w231743.w.IsRat y2 (R.Z ^ 20) (w231743.h / w231743.x) ∧ w225675 (w962033 y2) ≤ δ ∧
        dist y2 ((w231743.x ^ 10).toNNReal • R.w367924 X w698149) ≤ (R.sc'.T)⁻¹) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := w535383.w905766 hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := w535383.w112591 hH β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := w535383.w534973 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₄, h₄⟩ := w535383.w857119 (L := L) β₀ A a K₀ Q cH
  obtain ⟨w319233, h₅⟩ := w535383.w396495 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₆, h₆⟩ := w497097.v075138 (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max c₁ (max c₂ (max c₃ (max c₄ w319233)))) c₆, ?_⟩
  intro w402844 hc₀ w908345 w066321 c B
  have hc := le_trans (le_max_left _ _) hc₀
  have w857313 : c₆ ≤ w402844 := le_trans (le_max_right _ _) hc₀
  have hc₁ : c₁ ≤ w402844 := le_trans (le_max_left _ _) hc
  have hc₂ : c₂ ≤ w402844 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hc₃ : c₃ ≤ w402844 :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hc
  have hc₄ : c₄ ≤ w402844 := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hc
  have w462591 : w319233 ≤ w402844 := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hc
  obtain ⟨x₁, k₁⟩ := h₁ w402844 hc₁ w908345 w066321 c B
  obtain ⟨x₂, k₂⟩ := h₂ w402844 hc₂ w908345 w066321 c B
  obtain ⟨x₃, k₃⟩ := h₃ w402844 hc₃ w908345 w066321 c B
  obtain ⟨x₄, k₄⟩ := h₄ w402844 hc₄ w908345 w066321 c B
  obtain ⟨x₅, w405401⟩ := h₅ w402844 w462591 w908345 w066321 c B
  obtain ⟨x₆, w020633⟩ := h₆ w402844 w857313 w908345 w066321 c B
  refine ⟨max (max 1 (max x₁ (max x₂ (max x₃ (max x₄ x₅))))) x₆, ?_⟩
  intro w231743 R hx₀ X w698149 w073787 δ
  have hx := le_trans (le_max_left _ _) hx₀
  have w160290 : x₆ ≤ w231743.x := le_trans (le_max_right _ _) hx₀
  have hxs : max x₁ (max x₂ (max x₃ (max x₄ x₅))) ≤ w231743.x := le_trans (le_max_right _ _) hx
  have hx₁ : x₁ ≤ w231743.x := le_trans (le_max_left _ _) hxs
  have hx₂ : x₂ ≤ w231743.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxs
  have hx₃ : x₃ ≤ w231743.x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hxs
  have w198760 : x₄ ≤ w231743.x := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hxs
  have w694310 : x₅ ≤ w231743.x := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hxs
  haveI := w231743.w107780
  haveI : NeZero (Q ^ R.r') := ⟨pow_ne_zero _ R.w325845.ne_zero⟩
  obtain ⟨w644127, w905486, w255022, w368421, w009924, w081952, w289995, hrange, w244452, hdist, w653026, w064593⟩ := k₃ w231743 R hx₃
  obtain ⟨w721042, w315701, hc1, w009678⟩ := w405401 w231743 R w694310 X w698149 w073787
  obtain ⟨-, -, -, hT, hA, -⟩ := w020633 w231743 R w160290
  obtain ⟨hsplit, hN, -⟩ := w535383.w973936 R X w698149 w073787 hT hA
  obtain ⟨y, hyR, w590547⟩ := k₁ w231743 R hx₁ X w698149 w073787
  obtain ⟨z, w484762, w775185⟩ := k₂ w231743 R hx₂ X w698149 w073787
  obtain ⟨u, w020529, w916552, hud⟩ := w535383.w320243 w231743.w hyR w484762 w081952 w289995 (hsplit ▸ hN) w590547 w775185 w644127 w905486
  obtain ⟨w989778, w180920, hAn, w057948⟩ := k₄ w231743 R w198760 (w535383.w774157 R X w698149) w721042 hc1 1 le_rfl w081952 (w535383.w371869 R)
    w368421 w009924
  obtain ⟨y2, w132534, h2n, w682118⟩ := k₄ w231743 R w198760 (w535383.w486047 R X w698149) w315701 w009678 ((w231743.x ^ 10).toNNReal) w653026 w064593
    (w535383.w371869 R) w368421 w009924
  refine ⟨u, w989778, y2, ⟨?_, ?_, ?_⟩, ⟨?_, hAn, ?_⟩, ⟨?_, h2n, w682118⟩⟩
  · refine w883580.Field.Ext.IsRat.mono w020529 hrange ?_
    linarith
  · exact le_trans w916552 w255022
  · rw [hsplit]; exact le_trans hud hdist
  · exact w180920
  · rw [one_smul] at w057948; exact w057948
  · exact w132534

end w920300
