module
public import P.M93282
public import Mathlib.LinearAlgebra.SymplecticGroup

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

def w834333 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₂₁.map ((↑) : ℤ → ℂ) * τ + γ.toBlocks₂₂.map ((↑) : ℤ → ℂ)

def w412481 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  (γ.toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + γ.toBlocks₁₂.map ((↑) : ℤ → ℂ)) * (w834333 γ τ)⁻¹

private def w309633 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + γ.toBlocks₁₂.map ((↑) : ℤ → ℂ)

private lemma w210212 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    w412481 γ τ = w309633 γ τ * (w834333 γ τ)⁻¹ := rfl

private def imC (Z : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  (Z.map Complex.im).map ((↑) : ℝ → ℂ)

private lemma w203378 {R : Type*} [CommRing R] {A B C D σ τ : Matrix (Fin g) (Fin g) R}
    (h₁ : Aᵀ * C = Cᵀ * A) (h₂ : Bᵀ * D = Dᵀ * B) (h₃ : Aᵀ * D - Cᵀ * B = 1) :
    (σ * Cᵀ + Dᵀ) * (A * τ + B) - (σ * Aᵀ + Bᵀ) * (C * τ + D) = τ - σ := by
  have h₄ : Dᵀ * A - Bᵀ * C = 1 := by
    simpa [transpose_sub, transpose_mul] using congrArg transpose h₃
  calc _ = σ * (Cᵀ * A - Aᵀ * C) * τ - σ * (Aᵀ * D - Cᵀ * B) + (Dᵀ * A - Bᵀ * C) * τ
        + (Dᵀ * B - Bᵀ * D) := by noncomm_ring
    _ = τ - σ := by rw [h₁, h₂, h₃, h₄, sub_self, sub_self]; noncomm_ring

private lemma w477845 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (γ.toBlocks₁₁.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map ((↑) : ℤ → ℂ) =
        (γ.toBlocks₂₁.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map ((↑) : ℤ → ℂ) ∧
      (γ.toBlocks₁₂.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map ((↑) : ℤ → ℂ) =
        (γ.toBlocks₂₂.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map ((↑) : ℤ → ℂ) ∧
      (γ.toBlocks₁₁.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map ((↑) : ℤ → ℂ) -
        (γ.toBlocks₂₁.map ((↑) : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map ((↑) : ℤ → ℂ) = 1 := by
  rw [← fromBlocks_toBlocks γ, SymplecticGroup.fromBlocks_mem_iff] at hγ
  obtain ⟨h₁, h₂, h₃⟩ := hγ
  have e : ∀ X Y : Matrix (Fin g) (Fin g) ℤ,
      (X.map ((↑) : ℤ → ℂ))ᵀ * Y.map ((↑) : ℤ → ℂ) = (Int.castRingHom ℂ).mapMatrix (Xᵀ * Y) := by
    intro X Y
    rw [map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, transpose_map]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e, e, h₁]
  · rw [e, e, h₂]
  · rw [e, e, ← map_sub, h₃, map_one]

private lemma v940418 (X : Matrix (Fin g) (Fin g) ℤ) :
    (X.map ((↑) : ℤ → ℂ))ᴴ = (X.map ((↑) : ℤ → ℂ))ᵀ := by
  ext i j
  simp [conjTranspose_apply]

private lemma w583756 {Z : Matrix (Fin g) (Fin g) ℂ} (w512847 : Z.IsSymm) :
    Z - Zᴴ = (2 * I) • imC Z := by
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply, conjTranspose_apply, w512847.apply i j]
  apply Complex.ext
  · simp [imC]
  · simp [imC]; ring

private lemma w800663 (Z : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) :
    (star w ⬝ᵥ (imC Z *ᵥ w)).re =
      (fun i => (w i).re) ⬝ᵥ ((Z.map Complex.im) *ᵥ fun i => (w i).re) +
        (fun i => (w i).im) ⬝ᵥ ((Z.map Complex.im) *ᵥ fun i => (w i).im) := by
  simp only [dotProduct, mulVec, imC, Complex.re_sum, map_apply, Pi.star_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp

private lemma w938304 {Z : Matrix (Fin g) (Fin g) ℂ} (w512847 : (Z.map Complex.im).PosDef)
    {w : Fin g → ℂ} (hw : w ≠ 0) : 0 < (star w ⬝ᵥ (imC Z *ᵥ w)).re := by
  rw [w800663]
  have q : ∀ x : Fin g → ℝ, 0 ≤ x ⬝ᵥ ((Z.map Complex.im) *ᵥ x) := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · simpa using (w512847.dotProduct_mulVec_pos hx).le
  by_cases ha : (fun i => (w i).re) = 0
  · have hb : (fun i => (w i).im) ≠ 0 := by
      intro hb
      apply hw
      funext i
      exact Complex.ext (congrFun ha i) (congrFun hb i)
    have := w512847.dotProduct_mulVec_pos hb
    simp only [star_trivial] at this
    linarith [q (fun i => (w i).re)]
  · have := w512847.dotProduct_mulVec_pos ha
    simp only [star_trivial] at this
    linarith [q (fun i => (w i).im)]

private lemma w746683 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    (w834333 γ τ)ᴴ * w309633 γ τ - (w309633 γ τ)ᴴ * w834333 γ τ = τ - τᴴ := by
  obtain ⟨h₁, h₂, h₃⟩ := w477845 hγ
  simp only [w834333, w309633, conjTranspose_add, conjTranspose_mul, v940418]
  exact w203378 h₁ h₂ h₃

private lemma w969097 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    (w834333 γ τ)ᵀ * w309633 γ τ = (w309633 γ τ)ᵀ * w834333 γ τ := by
  obtain ⟨h₁, h₂, h₃⟩ := w477845 hγ
  have := w203378 (σ := τ) (τ := τ) h₁ h₂ h₃
  rw [sub_self, sub_eq_zero] at this
  simpa only [w834333, w309633, transpose_add, transpose_mul, hτ.eq] using this

theorem w817837 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) :
    (w834333 γ τ).det ≠ 0 := by
  intro w557112
  obtain ⟨v, w573381, w975856⟩ := exists_mulVec_eq_zero_iff.2 w557112
  have key := w746683 hγ τ
  rw [w583756 hτ.1] at key
  have h0 : star v ⬝ᵥ (((w834333 γ τ)ᴴ * w309633 γ τ - (w309633 γ τ)ᴴ * w834333 γ τ) *ᵥ v)
      = 0 := by
    rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, w975856, mulVec_zero,
      dotProduct_zero, sub_zero, dotProduct_mulVec, ← star_mulVec, w975856, star_zero, zero_dotProduct]
  rw [key, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_eq_zero] at h0
  rcases h0 with h0 | h0
  · simp at h0
  · have := w938304 hτ.2 w573381
    rw [h0] at this
    simp at this

private lemma w488448 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) :
    (w412481 γ τ).IsSymm := by
  have hM : IsUnit (w834333 γ τ).det := isUnit_iff_ne_zero.2 (w817837 hγ hτ)
  have w245137 : IsUnit (w834333 γ τ)ᵀ.det := by rwa [det_transpose]
  have h := w969097 hγ hτ.1
  rw [IsSymm, w210212, transpose_mul, transpose_nonsing_inv]
  calc ((w834333 γ τ)ᵀ)⁻¹ * (w309633 γ τ)ᵀ
      = ((w834333 γ τ)ᵀ)⁻¹ * ((w309633 γ τ)ᵀ * w834333 γ τ) * (w834333 γ τ)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hM, Matrix.mul_one]
    _ = ((w834333 γ τ)ᵀ)⁻¹ * ((w834333 γ τ)ᵀ * w309633 γ τ) * (w834333 γ τ)⁻¹ := by
        rw [h]
    _ = w309633 γ τ * (w834333 γ τ)⁻¹ := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ w245137, Matrix.one_mul]

private lemma w073277 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) :
    imC (w412481 γ τ) = ((w834333 γ τ)⁻¹)ᴴ * imC τ * (w834333 γ τ)⁻¹ := by
  have hM : IsUnit (w834333 γ τ).det := isUnit_iff_ne_zero.2 (w817837 hγ hτ)
  have h1 : ∀ X : Matrix (Fin g) (Fin g) ℂ,
      ((w834333 γ τ)⁻¹)ᴴ * ((w834333 γ τ)ᴴ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, ← conjTranspose_mul, mul_nonsing_inv _ hM, conjTranspose_one,
      Matrix.one_mul]
  have key := w746683 hγ τ
  rw [w583756 hτ.1] at key
  have e : (2 * I) • imC (w412481 γ τ) =
      (2 * I) • (((w834333 γ τ)⁻¹)ᴴ * imC τ * (w834333 γ τ)⁻¹) := by
    calc (2 * I) • imC (w412481 γ τ) = w412481 γ τ - (w412481 γ τ)ᴴ :=
          (w583756 (w488448 hγ hτ)).symm
      _ = ((w834333 γ τ)⁻¹)ᴴ * ((w834333 γ τ)ᴴ * w309633 γ τ -
            (w309633 γ τ)ᴴ * w834333 γ τ) * (w834333 γ τ)⁻¹ := by
          simp only [w210212, conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
            mul_nonsing_inv _ hM, Matrix.mul_one, h1]
      _ = (2 * I) • (((w834333 γ τ)⁻¹)ᴴ * imC τ * (w834333 γ τ)⁻¹) := by
          rw [key, Matrix.mul_smul, Matrix.smul_mul]
  exact smul_right_injective _ (by simp) e

theorem w707137 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) : w137641 (w412481 γ τ) := by
  refine ⟨w488448 hγ hτ, PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact (w488448 hγ hτ).map _
  · have hM : IsUnit (w834333 γ τ).det :=
      isUnit_iff_ne_zero.2 (w817837 hγ hτ)
    have hw : (w834333 γ τ)⁻¹ *ᵥ (fun i => (x i : ℂ)) ≠ 0 := by
      intro h0
      apply hx
      have h2 := congrArg (w834333 γ τ *ᵥ ·) h0
      simp only [mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec, mulVec_zero] at h2
      funext i
      simpa using congrFun h2 i
    have hpos := w938304 hτ.2 hw
    have e := w800663 (w412481 γ τ) (fun i => (x i : ℂ))
    rw [w073277 hγ hτ, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec] at e
    simp only [Complex.ofReal_re, Complex.ofReal_im] at e
    rw [e] at hpos
    rw [star_trivial]
    simpa using hpos

theorem w084149 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) :
    ((w412481 γ τ).map Complex.im).det * ‖(w834333 γ τ).det‖ ^ 2 = (τ.map Complex.im).det := by
  have hM : IsUnit (w834333 γ τ).det := isUnit_iff_ne_zero.2 (w817837 hγ hτ)
  have w557112 : ∀ Z : Matrix (Fin g) (Fin g) ℂ, ((Z.map Complex.im).det : ℂ) = (imC Z).det :=
    fun Z => Complex.ofRealHom.map_det _
  have hinv : (w834333 γ τ)⁻¹.det * (w834333 γ τ).det = 1 := by
    rw [← det_mul, nonsing_inv_mul _ hM, det_one]
  have hs : starRingEnd ℂ (w834333 γ τ)⁻¹.det * starRingEnd ℂ (w834333 γ τ).det = 1 := by
    rw [← map_mul, hinv, map_one]
  apply Complex.ofReal_injective
  push_cast
  rw [w557112, w557112, w073277 hγ hτ, det_mul, det_mul, det_conjTranspose, ← Complex.mul_conj',
    Complex.star_def]
  linear_combination (imC τ).det * (starRingEnd ℂ (w834333 γ τ)⁻¹.det *
    starRingEnd ℂ (w834333 γ τ).det) * hinv + (imC τ).det * hs

end w439130.w611278
