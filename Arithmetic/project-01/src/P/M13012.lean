module
public import P.M13323

public section

noncomputable section

namespace w439130.w611278

open Matrix

private theorem w844194 {n : Type*} [Fintype n] [DecidableEq n] (N : Matrix n n ℂ) :
    (-N)⁻¹ = -N⁻¹ := by
  by_cases h : IsUnit N.det
  · exact inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul N h])
  · have h' : ¬ IsUnit (-N).det := by
      simpa [det_neg, isUnit_iff_ne_zero] using h
    rw [nonsing_inv_apply_not_isUnit N h, nonsing_inv_apply_not_isUnit _ h', neg_zero]

private theorem w739270 {m n : Type*} {M : Matrix m n ℂ}
    (hM : ∀ i j, star (M i j) = M i j) : Mᴴ = Mᵀ := by
  ext i j
  exact hM j i

private theorem w905277 {n : Type*} [Fintype n] (S : Matrix n n ℝ)
    (v : n → ℂ) :
    (star v ⬝ᵥ S.map Complex.ofReal *ᵥ v).re =
      (fun i ↦ (v i).re) ⬝ᵥ S *ᵥ (fun i ↦ (v i).re) +
        (fun i ↦ (v i).im) ⬝ᵥ S *ᵥ (fun i ↦ (v i).im) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Complex.mul_re, Complex.mul_im]

private theorem w143599 {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.PosDef) {v : n → ℂ} (w573381 : star v ⬝ᵥ S.map Complex.ofReal *ᵥ v = 0) : v = 0 := by
  have h := congrArg Complex.re w573381
  rw [w905277, Complex.zero_re] at h
  have w795422 : (fun i ↦ (v i).re) = 0 := by
    by_contra w713276
    have hpos := hS.dotProduct_mulVec_pos w713276
    have hnn := hS.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ (v i).im)
    rw [star_trivial] at hpos hnn
    linarith
  have w588651 : (fun i ↦ (v i).im) = 0 := by
    by_contra w713276
    have hpos := hS.dotProduct_mulVec_pos w713276
    have hnn := hS.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ (v i).re)
    rw [star_trivial] at hpos hnn
    linarith
  funext i
  exact Complex.ext (congrFun w795422 i) (congrFun w588651 i)

private theorem w355612 {g : ℕ} {δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hδ : δ ∈ symplecticGroup (Fin g) ℤ) (hτ : w137641 τ) :
    (w105714 δ τ).det ≠ 0 := by
  have hmem : δ.map (Int.cast : ℤ → ℂ) ∈ symplecticGroup (Fin g) ℂ := by
    have := SymplecticGroup.map_mem hδ (Int.castRingHom ℂ)
    rwa [Int.coe_castRingHom] at this
  rw [← fromBlocks_toBlocks (δ.map (Int.cast : ℤ → ℂ))] at hmem
  obtain ⟨h1, h2, h3⟩ := SymplecticGroup.fromBlocks_mem_iff.1 hmem
  have w688553 : ∀ M : Matrix (Fin g) (Fin g) ℂ, (∀ i j, ∃ k : ℤ, M i j = k) → Mᴴ = Mᵀ := by
    intro M hM
    refine w739270 fun i j ↦ ?_
    obtain ⟨k, hk⟩ := hM i j
    rw [hk]
    simp
  set A := (δ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁
  set B := (δ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂
  set C := (δ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁
  set D := (δ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂
  have hA : Aᴴ = Aᵀ := w688553 A fun i j ↦ ⟨δ (Sum.inl i) (Sum.inl j), rfl⟩
  have hB : Bᴴ = Bᵀ := w688553 B fun i j ↦ ⟨δ (Sum.inl i) (Sum.inr j), rfl⟩
  have hC : Cᴴ = Cᵀ := w688553 C fun i j ↦ ⟨δ (Sum.inr i) (Sum.inl j), rfl⟩
  have hD : Dᴴ = Dᵀ := w688553 D fun i j ↦ ⟨δ (Sum.inr i) (Sum.inr j), rfl⟩
  have r1 : Cᵀ * A - Aᵀ * C = 0 := sub_eq_zero.2 h1.symm
  have r2 : Cᵀ * B - Aᵀ * D = -1 := by rw [← h3]; abel
  have w080042 : Dᵀ * A - Bᵀ * C = 1 := by
    have := congrArg transpose h3
    simpa [transpose_sub, transpose_mul] using this
  have w773159 : Dᵀ * B - Bᵀ * D = 0 := sub_eq_zero.2 h2.symm
  have key : (C * τ + D)ᴴ * (A * τ + B) - (A * τ + B)ᴴ * (C * τ + D) = τ - τᴴ := by
    simp only [conjTranspose_add, conjTranspose_mul, hA, hB, hC, hD]
    have e : (τᴴ * Cᵀ + Dᵀ) * (A * τ + B) - (τᴴ * Aᵀ + Bᵀ) * (C * τ + D) =
        τᴴ * (Cᵀ * A - Aᵀ * C) * τ + τᴴ * (Cᵀ * B - Aᵀ * D) + (Dᵀ * A - Bᵀ * C) * τ +
          (Dᵀ * B - Bᵀ * D) := by
      noncomm_ring
    rw [e, r1, r2, w080042, w773159]
    noncomm_ring
  have w466921 : τ - τᴴ = (2 * Complex.I) • (τ.map Complex.im).map Complex.ofReal := by
    ext i j
    have hs : τ j i = τ i j := congrFun (congrFun hτ.1 i) j
    simp only [Matrix.sub_apply, conjTranspose_apply, hs, Matrix.smul_apply, map_apply,
      smul_eq_mul]
    apply Complex.ext
    · simp
    · simp
      ring
  change (C * τ + D).det ≠ 0
  rw [Ne, ← exists_mulVec_eq_zero_iff]
  rintro ⟨v, w573381, w082042⟩
  apply w573381
  apply w143599 hτ.2
  have h0 : star v ⬝ᵥ ((C * τ + D)ᴴ * (A * τ + B) - (A * τ + B)ᴴ * (C * τ + D)) *ᵥ v = 0 := by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, w082042, mulVec_zero, sub_zero,
      dotProduct_mulVec, ← star_mulVec, w082042, star_zero, zero_dotProduct]
  rw [key, w466921, smul_mulVec, dotProduct_smul, smul_eq_mul] at h0
  exact (mul_eq_zero.1 h0).resolve_left (by simp [Complex.ext_iff])

private theorem w525479 {g : ℕ}
    (γ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (hY : (w105714 δ τ).det ≠ 0) :
    w004090 (γ * δ) τ = w004090 γ (w004090 δ τ) := by
  have w428092 : (γ * δ).map (Int.cast : ℤ → ℂ) =
      γ.map (Int.cast : ℤ → ℂ) * δ.map (Int.cast : ℤ → ℂ) :=
    Matrix.map_mul (f := Int.castRingHom ℂ)
  have w728137 : γ.map (Int.cast : ℤ → ℂ) * δ.map (Int.cast : ℤ → ℂ) =
      fromBlocks
        ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * (δ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ +
          (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ * (δ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁)
        ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * (δ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ +
          (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ * (δ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂)
        ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ * (δ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ +
          (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂ * (δ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁)
        ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ * (δ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ +
          (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂ * (δ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂) := by
    conv_lhs => rw [← fromBlocks_toBlocks (γ.map (Int.cast : ℤ → ℂ)),
      ← fromBlocks_toBlocks (δ.map (Int.cast : ℤ → ℂ))]
    rw [fromBlocks_multiply]
  simp only [w004090, w105714] at hY ⊢
  rw [w428092, w728137, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂]
  set A₁ := (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁
  set B₁ := (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂
  set C₁ := (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁
  set D₁ := (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂
  set A₂ := (δ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁
  set B₂ := (δ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂
  set C₂ := (δ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁
  set D₂ := (δ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂
  have w388665 : IsUnit (C₂ * τ + D₂).det := isUnit_iff_ne_zero.2 hY
  have e1 : (A₁ * A₂ + B₁ * C₂) * τ + (A₁ * B₂ + B₁ * D₂) =
      A₁ * (A₂ * τ + B₂) + B₁ * (C₂ * τ + D₂) := by noncomm_ring
  have e2 : (C₁ * A₂ + D₁ * C₂) * τ + (C₁ * B₂ + D₁ * D₂) =
      C₁ * (A₂ * τ + B₂) + D₁ * (C₂ * τ + D₂) := by noncomm_ring
  have w694113 : ∀ P Q : Matrix (Fin g) (Fin g) ℂ,
      P * ((A₂ * τ + B₂) * (C₂ * τ + D₂)⁻¹) + Q =
        (P * (A₂ * τ + B₂) + Q * (C₂ * τ + D₂)) * (C₂ * τ + D₂)⁻¹ := by
    intro P Q
    rw [add_mul (P * (A₂ * τ + B₂)), mul_assoc P, mul_assoc Q, mul_nonsing_inv _ w388665, mul_one]
  rw [e1, e2, w694113 A₁ B₁, w694113 C₁ D₁, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ w388665, mul_assoc,
    ← mul_assoc (C₂ * τ + D₂)⁻¹, nonsing_inv_mul _ w388665, one_mul]

private theorem w918152 {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : w004090 (-γ) τ = w004090 γ τ := by
  have hneg : (-γ).map (Int.cast : ℤ → ℂ) = -γ.map (Int.cast : ℤ → ℂ) := by
    ext i j
    simp
  simp only [w004090, w105714, hneg]
  have hb : ∀ M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ,
      (-M).toBlocks₁₁ = -M.toBlocks₁₁ ∧ (-M).toBlocks₁₂ = -M.toBlocks₁₂ ∧
        (-M).toBlocks₂₁ = -M.toBlocks₂₁ ∧ (-M).toBlocks₂₂ = -M.toBlocks₂₂ :=
    fun M ↦ ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨w747348, w583709, w462446, w810668⟩ := hb (γ.map (Int.cast : ℤ → ℂ))
  rw [w747348, w583709, w462446, w810668, Matrix.neg_mul, Matrix.neg_mul, ← neg_add, ← neg_add, w844194,
    neg_mul_neg]

theorem w543235 : w365179 := by
  intro g γ δ τ _ hδ hτ
  exact ⟨w525479 γ δ τ (w355612 hδ hτ),
    w918152 γ τ⟩

end w439130.w611278

