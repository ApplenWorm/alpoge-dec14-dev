module
public import P.M07929

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace w883580.Field
open w357961 w903466 v767560

theorem w566344 {𝔏 : Type} [w694147 𝔏] (χ : 𝔏 → ℝ) (hbot : χ ⊥ = 0) (htop : χ ⊤ = 0)
    {y : w560912 𝔏} {δ R : ℝ} (hδ : 0 < δ) (my : w510657 y δ R) :
    ∫ a, χ (y.step a) =
      δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) (⌊R / δ⌋₊ : ℤ), χ (y.step ((i : ℝ) * δ)) := by
  obtain ⟨hY, w131987⟩ := w357961.w510657.w616492 hδ my (le_refl ⌊R / δ⌋₊)
  have w990265 : (fun a => χ (y.step a)) =
      fun a => (fun i : ℤ => χ (y.step ((i : ℝ) * δ))) ⌈a / δ⌉ := by
    funext a
    exact congrArg χ (w357961.w510657.v200390 my a)
  rw [w990265]
  refine w357961.w449887 hδ (fun i : ℤ => χ (y.step ((i : ℝ) * δ)))
    (Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) (⌊R / δ⌋₊ : ℤ)) ?_
  intro i hi
  simp only [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hi
  rcases hi with hi | hi
  · have h1 : y.step ((i : ℝ) * δ) = ⊤ := by
      refine le_antisymm le_top ?_
      rw [← w131987]
      exact hY.anti hi
    simp only [h1, htop]
  · simp only [hY.bot i hi, hbot]

theorem w559778 {𝔏 : Type} [w694147 𝔏] (χ : 𝔏 → ℝ) (hbot : χ ⊥ = 0) (htop : χ ⊤ = 0)
    {y z : w560912 𝔏} {δ R : ℝ} (hδ : 0 < δ) (my : w510657 y δ R) (w646542 : w510657 z δ R) :
    ∫ c, χ ((y ⊞₂ z).step c) =
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊ : ℤ),
        χ (w357961.v631890.conv ⌊R / δ⌋₊ (fun j : ℤ => y.step ((j : ℝ) * δ))
          (fun j : ℤ => z.step ((j : ℝ) * δ)) i) := by
  obtain ⟨hY, w131987⟩ := w357961.w510657.w616492 hδ my (le_refl ⌊R / δ⌋₊)
  obtain ⟨w512847, w465970⟩ := w357961.w510657.w616492 hδ w646542 (le_refl ⌊R / δ⌋₊)
  have w990265 : (fun c => χ ((y ⊞₂ z).step c)) =
      fun c => (fun i : ℤ => χ (w357961.v631890.conv ⌊R / δ⌋₊ (fun j : ℤ => y.step ((j : ℝ) * δ))
        (fun j : ℤ => z.step ((j : ℝ) * δ)) i)) ⌈c / δ⌉ := by
    funext c
    exact congrArg χ (w357961.w510657.w074669 hδ my w646542 c)
  rw [w990265]
  refine w357961.w449887 hδ (fun i : ℤ => χ (w357961.v631890.conv ⌊R / δ⌋₊
    (fun j : ℤ => y.step ((j : ℝ) * δ)) (fun j : ℤ => z.step ((j : ℝ) * δ)) i))
    (Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊ : ℤ)) ?_
  intro i hi
  simp only [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hi
  rcases hi with hi | hi
  · have w922698 : z.step (((i - -(⌊R / δ⌋₊ : ℤ) : ℤ) : ℝ) * δ) = ⊤ := by
      refine le_antisymm le_top ?_
      rw [← w465970]
      exact w512847.anti (by omega)
    have h1 : w357961.v631890.conv ⌊R / δ⌋₊ (fun j : ℤ => y.step ((j : ℝ) * δ))
        (fun j : ℤ => z.step ((j : ℝ) * δ)) i = ⊤ := by
      refine le_antisymm le_top ?_
      have hle := w357961.v631890.w235135 hY w512847.anti i (-(⌊R / δ⌋₊ : ℤ))
      simp only [w131987, w922698, top_inf_eq] at hle
      exact hle
    simp only [h1, htop]
  · simp only [w357961.v631890.w641582 w512847 hi, hbot]

theorem w088303 {𝔏 : Type} [w694147 𝔏] (χ : 𝔏 → ℝ) (P : Set 𝔏)
    (hsup : ∀ a ∈ P, ∀ b ∈ P, a ⊔ b ∈ P) (hinf : ∀ a ∈ P, ∀ b ∈ P, a ⊓ b ∈ P)
    (hbot : χ ⊥ = 0) (htop : χ ⊤ = 0) {e : ℝ} (he : 0 ≤ e)
    (hχ : ∀ a ∈ P, ∀ b ∈ P, χ a + χ b - e ≤ χ (a ⊔ b) + χ (a ⊓ b))
    {y z : w560912 𝔏} (hy : ∀ a, y.step a ∈ P) (hz : ∀ a, z.step a ∈ P) {δ R : ℝ} (hδ : 0 < δ) (w899938 : δ ≤ R)
    (my : w510657 y δ R) (w646542 : w510657 z δ R) :
    (∫ a, χ (y.step a)) + (∫ a, χ (z.step a)) - 24 * e * R * Real.log (2 * R / δ) ≤
      ∫ a, χ ((y ⊞₂ z).step a) := by
  have hx : (1 : ℝ) ≤ R / δ := (one_le_div hδ).mpr w899938
  obtain ⟨q, hq, hqb⟩ := w357961.w619842 hx
  obtain ⟨hY, w131987⟩ := w357961.w510657.w616492 hδ my (le_refl ⌊R / δ⌋₊)
  obtain ⟨w512847, w465970⟩ := w357961.w510657.w616492 hδ w646542 (le_refl ⌊R / δ⌋₊)
  have w137697 := w357961.v631890.w595259 hY w512847 hq (w131987.trans w465970.symm) (fun a => a ∈ P)
    (fun j => ⟨hy _, hz _⟩) (fun a b ha hb => hsup a ha b hb) (fun a b ha hb => hinf a ha b hb) χ hbot e
    (fun a b ha hb => hχ a ha b hb)
  rw [Finset.sum_add_distrib] at w137697
  beta_reduce at w137697
  rw [w566344 χ hbot htop hδ my, w566344 χ hbot htop hδ w646542,
    w559778 χ hbot htop hδ my w646542]
  have h2 : 2 * (R / δ) = 2 * R / δ := by ring
  have w128125 : δ * ((2 : ℝ) ^ q * (q + 1)) ≤ 24 * R * Real.log (2 * R / δ) := by
    have h3 := mul_le_mul_of_nonneg_left hqb hδ.le
    rw [h2, show δ * (24 * (R / δ) * Real.log (2 * R / δ)) =
      24 * R * Real.log (2 * R / δ) * (δ / δ) by ring, div_self hδ.ne', mul_one] at h3
    exact h3
  have h4 := mul_le_mul_of_nonneg_left w137697 hδ.le
  have h5 := mul_le_mul_of_nonneg_left w128125 he
  nlinarith [h4, h5]

end w883580.Field
