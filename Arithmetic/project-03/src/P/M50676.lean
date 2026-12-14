module

public import P.M52356

@[expose] public section

noncomputable section

namespace w387988.w623502

open Module w387988.w295499 ComplexConjugate

private lemma w072449 {S : Set ℂ} (hS : w209991 S)
    {α : ℂ} (β : ℂ) {r : ℚ} (hα : ‖α‖ = r) :
    w209991 ((fun z ↦ α * z + β) '' S) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
  obtain ⟨q, hq⟩ := hS z hz z' hz'
  exact ⟨r * q, by rw [add_sub_add_right_eq_sub, ← mul_sub, norm_mul, hα, hq]; push_cast; ring⟩

variable {K : Type} [Field K] [NumberField K]

private lemma w649209 {σ : K ≃ₐ[ℚ] K} {τ : K →+* ℂ}
    (hτ : ∀ x, τ (σ x) = conj (τ x)) {S : Set ℂ} (hS : w209991 S) :
    w661919 σ (τ ⁻¹' S) := by
  intro x hx y hy
  obtain ⟨q, hq⟩ := hS _ hx _ hy
  refine ⟨q, τ.injective ?_⟩
  rw [map_mul, hτ, Complex.mul_conj', map_sub, hq, map_pow, map_ratCast]
  push_cast
  rfl

private lemma w472216 {σ : K ≃ₐ[ℚ] K} {τ : K →+* ℂ}
    (hτ : ∀ x, τ (σ x) = conj (τ x)) (hC : w790145) {S : Set ℂ} {α β : ℂ} (hα : α ≠ 0)
    {B : ℕ} (w740289 : ∀ T ⊆ S, Collinear ℝ T ∨ EuclideanGeometry.Cospherical T → T.encard ≤ B) :
    w895957 σ (τ ⁻¹' ((fun z ↦ α * z + β) '' S)) B := by
  intro a b c d w713276
  have hne' : (τ a, τ b, τ c, τ d) ≠ (0, 0, 0, 0) := by
    contrapose! w713276
    simp only [Prod.mk.injEq, map_eq_zero_iff τ τ.injective] at w713276 ⊢
    exact w713276
  let T := {z ∈ S | τ a * (α * z + β) * conj (α * z + β) + τ b * (α * z + β) +
    τ c * conj (α * z + β) + τ d = 0}
  have hT : T.encard ≤ B :=
    w740289 T (Set.sep_subset _ _) (hC α β _ _ _ _ T hα hne' fun z hz ↦ hz.2)
  refine le_trans ?_ hT
  rw [← τ.injective.encard_image]
  refine (Set.encard_le_encard ?_).trans (Set.encard_image_le (fun z ↦ α * z + β) T)
  rintro _ ⟨x, ⟨⟨z, hz, hzx⟩, hx⟩, rfl⟩
  refine ⟨z, ⟨hz, ?_⟩, hzx⟩
  have h := congrArg τ hx
  simp only [map_add, map_mul, hτ, map_zero] at h
  simp only at hzx
  rw [hzx]
  exact h

theorem w899796 : w350973 := by
  intro hU hQ hI hC B N hCB w784561 S hS hlt
  by_cases w032200 : ∃ T ⊆ S, B < T.encard ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)
  · obtain ⟨T, hTS, hT, w353262⟩ := w032200
    exact w784561 S T hS hTS hT w353262
  exfalso
  have w740289 : ∀ T ⊆ S, Collinear ℝ T ∨ EuclideanGeometry.Cospherical T → T.encard ≤ B :=
    fun T hTS h ↦ not_lt.1 fun hB ↦ w032200 ⟨T, hTS, hB, h⟩
  have hB : (B : ℕ∞) < S.encard := lt_of_le_of_lt (by exact_mod_cast (by omega : B ≤ B + N + 1)) hlt
  have hN : (N : ℕ∞) < S.encard := lt_of_le_of_lt (by exact_mod_cast (by omega : N ≤ B + N + 1)) hlt
  obtain ⟨U, O, hU', hO, w683070⟩ := Set.one_lt_encard_iff.1
    (lt_of_le_of_lt (by exact_mod_cast (by omega : 1 ≤ B + N + 1)) hlt)
  set α : ℂ := (U - O)⁻¹ with w283081
  have hα : α ≠ 0 := inv_ne_zero (sub_ne_zero.2 w683070)
  let w : ℂ → ℂ := fun z ↦ α * z + (-O * α)
  have w526654 : α * (U - O) = 1 := inv_mul_cancel₀ (sub_ne_zero.2 w683070)
  have hw : Function.Injective w := fun z z' h ↦ mul_left_cancel₀ hα (add_right_cancel h)
  obtain ⟨q, hq⟩ := hS U hU' O hO
  have hS₁ : w209991 (w '' S) :=
    w072449 hS (-O * α) (r := q⁻¹) (by
      rw [w283081, norm_inv, hq]; push_cast; rfl)
  by_cases w688553 : ∀ z ∈ S, (w z).im = 0
  · refine hB.not_ge (w740289 S subset_rfl (hC α (-O * α) 0 1 (-1) 0 S hα (by simp) ?_))
    intro z hz
    rw [Complex.conj_eq_iff_im.2 (w688553 z hz)]
    ring
  obtain ⟨z₀, hz₀, w588651⟩ := not_forall₂.1 w688553
  have h0 : (0 : ℂ) ∈ w '' S := ⟨O, hO, by simp only [w]; ring⟩
  have h1 : (1 : ℂ) ∈ w '' S := ⟨U, hU', by simp only [w]; linear_combination w526654⟩
  obtain ⟨k, hk, w581550⟩ := hU _ hS₁ h0 h1 ⟨w z₀, ⟨z₀, hz₀, rfl⟩, w588651⟩
  obtain ⟨K, _, _, σ, τ, hτ, hfix, hsurj⟩ := hQ k hk
  have hrange : w '' S ⊆ Set.range τ := by
    intro u hu
    obtain ⟨a, b, rfl⟩ := w581550 u hu
    exact hsurj a b
  have w466155 : ∀ x, σ (σ x) = x := fun x ↦ τ.injective (by rw [hτ, hτ, Complex.conj_conj])
  obtain ⟨x₀, hx₀⟩ := hrange ⟨z₀, hz₀, rfl⟩
  have w621592 : ∃ x, σ x ≠ x := ⟨x₀, fun h ↦ w588651 (Complex.conj_eq_iff_im.1 (by
    rw [← hx₀, ← hτ, h]))⟩
  have hcard : (τ ⁻¹' (w '' S)).encard = S.encard := by
    rw [← τ.injective.encard_image, Set.image_preimage_eq_of_subset hrange, hw.encard_image]
  refine hN.not_ge (hcard ▸ hCB K σ _ (hI K σ w466155 hfix w621592) (w649209 hτ hS₁)
    (w472216 hτ hC hα w740289))

end w387988.w623502
