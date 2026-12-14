module
public import P.M13323

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex
open scoped MatrixOrder

private lemma w609876 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L V R : Matrix ι ι ℂ) (hV : V ∈ unitaryGroup ι ℂ) (i j : ι) :
    ‖(L * V * R) i j‖ ≤ ∑ b, ∑ a, ‖L i a‖ * ‖R b j‖ := by
  rw [mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_mul, mul_apply]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (norm_nonneg _) (entry_norm_bound_of_unitary hV a b)) (norm_nonneg _)

private lemma w631714 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : Matrix ι ι ℤ) (hγ : IsUnit γ) (C : ι → ι → ℝ)
    (hC : ∀ k i j, |(((γ ^ k) i j : ℤ) : ℝ)| ≤ C i j) :
    ∃ k : ℕ, 0 < k ∧ γ ^ k = 1 := by
  have hmem : ∀ k i j, (γ ^ k) i j ∈ Finset.Icc (-⌈C i j⌉) ⌈C i j⌉ := by
    intro k i j
    have h1 : (((|(γ ^ k) i j| : ℤ)) : ℝ) ≤ (⌈C i j⌉ : ℝ) := by
      push_cast
      exact (hC k i j).trans (Int.le_ceil _)
    have h2 : |(γ ^ k) i j| ≤ ⌈C i j⌉ := by exact_mod_cast h1
    rw [Finset.mem_Icc]
    exact abs_le.mp h2
  let f : ℕ → (i j : ι) → Finset.Icc (-⌈C i j⌉) ⌈C i j⌉ := fun k i j => ⟨(γ ^ k) i j, hmem k i j⟩
  have w462571 : ∀ {a b : ℕ}, f a = f b → a < b → ∃ k : ℕ, 0 < k ∧ γ ^ k = 1 := by
    intro a b hab hlt
    have heq : γ ^ a = γ ^ b := by
      ext i j
      exact congrArg Subtype.val (congrFun (congrFun hab i) j)
    refine ⟨b - a, Nat.sub_pos_of_lt hlt, ?_⟩
    apply (hγ.pow a).mul_left_cancel
    rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, heq]
  obtain ⟨a, b, w713276, hab⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne w713276 with h | h
  · exact w462571 hab h
  · exact w462571 hab.symm h

variable {g : ℕ}

private lemma w320857 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (hfix : w004090 γ τ = τ) :
    IsUnit (w105714 γ τ).det := by
  by_contra h
  rcases isEmpty_or_nonempty (Fin g) with hg | ⟨⟨i⟩⟩
  · exact h (by rw [det_isEmpty]; exact isUnit_one)
  have h0 : τ = 0 := by
    rw [← hfix, w004090, nonsing_inv_apply_not_isUnit _ h, Matrix.mul_zero]
  have hpos := hτ.2.diag_pos (i := i)
  simp [h0] at hpos

private lemma w102806 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (hfix : w004090 γ τ = τ) :
    (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ =
      τ * w105714 γ τ := by
  have w774790 : ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) *
      (w105714 γ τ)⁻¹ = τ := hfix
  calc _ = ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) *
        (w105714 γ τ)⁻¹ * w105714 γ τ :=
        (nonsing_inv_mul_cancel_right _ _ (w320857 hτ hfix)).symm
    _ = τ * w105714 γ τ := by rw [w774790]

private lemma w931579 (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ)
    (Y Z : Matrix (Fin g) (Fin g) ℂ) :
    ((fromBlocks Y 0 0 Z)ᴴ * M * fromBlocks Y 0 0 Z).toBlocks₁₁ = Yᴴ * M.toBlocks₁₁ * Y := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  simp [fromBlocks_conjTranspose, fromBlocks_multiply]

private lemma w858118 (τ σ : Matrix (Fin g) (Fin g) ℂ) :
    ((fromBlocks τ σ 1 1)ᴴ * J (Fin g) ℂ * fromBlocks τ σ 1 1).toBlocks₁₁ = τ - τᴴ := by
  simp [J, fromBlocks_conjTranspose, fromBlocks_multiply]
  abel


private lemma w400502 (Γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ)
    (hΓ : Γ.map (starRingEnd ℂ) = Γ) (τ Y : Matrix (Fin g) (Fin g) ℂ)
    (h1 : Γ.toBlocks₁₁ * τ + Γ.toBlocks₁₂ = τ * Y) (h2 : Γ.toBlocks₂₁ * τ + Γ.toBlocks₂₂ = Y) :
    Γ * fromBlocks τ (τ.map (starRingEnd ℂ)) 1 1 =
      fromBlocks τ (τ.map (starRingEnd ℂ)) 1 1 *
        fromBlocks Y 0 0 (Y.map (starRingEnd ℂ)) := by
  have hA : Γ.toBlocks₁₁.map (starRingEnd ℂ) = Γ.toBlocks₁₁ := congrArg toBlocks₁₁ hΓ
  have hB : Γ.toBlocks₁₂.map (starRingEnd ℂ) = Γ.toBlocks₁₂ := congrArg toBlocks₁₂ hΓ
  have hC : Γ.toBlocks₂₁.map (starRingEnd ℂ) = Γ.toBlocks₂₁ := congrArg toBlocks₂₁ hΓ
  have hD : Γ.toBlocks₂₂.map (starRingEnd ℂ) = Γ.toBlocks₂₂ := congrArg toBlocks₂₂ hΓ
  have w860464 := congrArg (starRingEnd ℂ).mapMatrix h1
  have h2' := congrArg (starRingEnd ℂ).mapMatrix h2
  simp only [map_add, map_mul, RingHom.mapMatrix_apply, hA, hB] at w860464
  simp only [map_add, RingHom.mapMatrix_apply, map_mul, hC, hD] at h2'
  conv_lhs => rw [← fromBlocks_toBlocks Γ]
  rw [fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.one_mul, add_zero, zero_add]
  rw [h1, h2, w860464, h2']

theorem w051202 : w405913 := by
  intro g γ τ hγ hτ hfix
  set Γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ := γ.map (Int.cast : ℤ → ℂ) with w233997
  set Y := w105714 γ τ with w850221
  have w388665 : IsUnit Y.det := w320857 hτ hfix
  have w432664 : Γ.map (starRingEnd ℂ) = Γ := by
    ext i j
    simp [w233997]
  have w651521 : Γᴴ = Γᵀ := by
    ext i j
    simp [w233997, conjTranspose_apply]
  have w299032 : Γᵀ * J (Fin g) ℂ * Γ = J (Fin g) ℂ := by
    have := SymplecticGroup.mem_iff'.mp (SymplecticGroup.map_mem hγ (Int.castRingHom ℂ))
    simpa [w233997] using this
  set Q : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ := fromBlocks τ (τ.map (starRingEnd ℂ)) 1 1
    with w880091
  set w806956 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ := fromBlocks Y 0 0 (Y.map (starRingEnd ℂ))
    with w823230
  have hQ : Γ * Q = Q * w806956 :=
    w400502 Γ w432664 τ Y (w102806 hτ hfix) rfl
  have hM : Qᴴ * J (Fin g) ℂ * Q = w806956ᴴ * (Qᴴ * J (Fin g) ℂ * Q) * w806956 := by
    calc Qᴴ * J (Fin g) ℂ * Q = Qᴴ * (Γᵀ * J (Fin g) ℂ * Γ) * Q := by rw [w299032]
      _ = (Γ * Q)ᴴ * J (Fin g) ℂ * (Γ * Q) := by
        rw [conjTranspose_mul, w651521]; simp only [Matrix.mul_assoc]
      _ = w806956ᴴ * (Qᴴ * J (Fin g) ℂ * Q) * w806956 := by
        rw [hQ, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have hY : Yᴴ * (τ - τᴴ) * Y = τ - τᴴ := by
    have := congrArg toBlocks₁₁ hM
    rw [w931579, w858118] at this
    exact this.symm
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hτ.2.posSemidef.nonneg
  set B : Matrix (Fin g) (Fin g) ℂ := R.map ((↑) : ℝ → ℂ) with w332491
  have hsym : ∀ i j, τ j i = τ i j := fun i j => by simpa using congrFun₂ hτ.1 i j
  have w157987 : τᴴ = τ.map (starRingEnd ℂ) := by
    ext i j
    simp [conjTranspose_apply, hsym]
  have hT : τ - τᴴ = (2 * I) • (Bᴴ * B) := by
    ext i j
    have hij := congrFun₂ hR i j
    simp only [Matrix.map_apply, star_eq_conjTranspose, mul_apply, conjTranspose_apply,
      star_trivial] at hij
    simp only [Matrix.sub_apply, conjTranspose_apply, hsym, Matrix.smul_apply, mul_apply, w332491,
      Matrix.map_apply, smul_eq_mul, RCLike.star_def, Complex.sub_conj, hij]
    push_cast
    simp only [Complex.conj_ofReal]
    ring
  have w505083 : R.det ≠ 0 := by
    have hpos := hτ.2.det_pos
    rw [hR, det_mul, star_eq_conjTranspose, det_conjTranspose, star_trivial] at hpos
    intro h0
    rw [h0, mul_zero] at hpos
    exact lt_irrefl _ hpos
  have w259668 : B.det = (R.det : ℂ) := by rw [w332491]; exact (Complex.ofRealHom.map_det R).symm
  have w907695 : B.det ≠ 0 := by rw [w259668]; exact_mod_cast w505083
  have w955620 : IsUnit B.det := isUnit_iff_ne_zero.mpr w907695
  have w223212 : IsUnit Bᴴ.det := by
    rw [det_conjTranspose]
    exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr w907695)
  have hI : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  have w881476 : Yᴴ * (Bᴴ * B) * Y = Bᴴ * B := by
    rw [hT, Matrix.mul_smul, Matrix.smul_mul] at hY
    exact smul_right_injective _ hI hY
  set U := B * Y * B⁻¹ with w119769
  have w492985 : Uᴴ * U = 1 := by
    have e : Uᴴ * U = (Bᴴ)⁻¹ * (Yᴴ * (Bᴴ * B) * Y * B⁻¹) := by
      simp only [w119769, conjTranspose_mul, conjTranspose_nonsing_inv, Matrix.mul_assoc]
    rw [e, w881476, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ w223212, mul_nonsing_inv _ w955620]
  set V : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ := fromBlocks U 0 0 (U.map (starRingEnd ℂ))
    with w885043
  have hV : V ∈ unitaryGroup (Fin g ⊕ Fin g) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    have hUc : (U.map (starRingEnd ℂ))ᴴ * U.map (starRingEnd ℂ) = 1 := by
      have : (U.map (starRingEnd ℂ))ᴴ = Uᴴ.map (starRingEnd ℂ) := by
        ext i j
        simp [conjTranspose_apply]
      rw [this, ← Matrix.map_mul, w492985]
      simp
    rw [w885043, fromBlocks_conjTranspose, fromBlocks_multiply]
    simp [w492985, hUc]
  set E : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ := fromBlocks B 0 0 (B.map (starRingEnd ℂ))
    with w730890
  have w109544 : U * B = B * Y := by rw [w119769, nonsing_inv_mul_cancel_right _ _ w955620]
  have w193190 : E * w806956 = V * E := by
    have w191172 := congrArg (starRingEnd ℂ).mapMatrix w109544
    simp only [map_mul, RingHom.mapMatrix_apply] at w191172
    rw [w730890, w823230, w885043, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [w109544, w191172]
  have w659561 : IsUnit Q.det := by
    rw [w880091, det_fromBlocks_one₂₂, Matrix.mul_one, ← w157987, hT, det_smul, det_mul,
      det_conjTranspose]
    exact isUnit_iff_ne_zero.mpr
      (mul_ne_zero (pow_ne_zero _ hI) (mul_ne_zero (star_ne_zero.mpr w907695) w907695))
  have w904687 : IsUnit E.det := by
    rw [w730890, det_fromBlocks_zero₂₁]
    have : (B.map (starRingEnd ℂ)).det = starRingEnd ℂ B.det := ((starRingEnd ℂ).map_det B).symm
    rw [this]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero w907695 ((map_ne_zero _).mpr w907695))
  have w462571 : ∀ k : ℕ, Γ ^ k = Q * E⁻¹ * V ^ k * (E * Q⁻¹) := by
    intro k
    have h1 : Q * w806956 ^ k = Γ ^ k * Q :=
      SemiconjBy.pow_right (show SemiconjBy Q w806956 Γ from hQ.symm) k
    have h2 : E * w806956 ^ k = V ^ k * E := SemiconjBy.pow_right (show SemiconjBy E w806956 V from w193190) k
    have h3 : w806956 ^ k = E⁻¹ * (V ^ k * E) := by rw [← h2, nonsing_inv_mul_cancel_left _ _ w904687]
    calc Γ ^ k = Γ ^ k * Q * Q⁻¹ := (mul_nonsing_inv_cancel_right _ _ w659561).symm
      _ = Q * w806956 ^ k * Q⁻¹ := by rw [h1]
      _ = Q * E⁻¹ * V ^ k * (E * Q⁻¹) := by rw [h3]; simp only [Matrix.mul_assoc]
  have w891441 : IsUnit γ := (isUnit_iff_isUnit_det γ).mpr (SymplecticGroup.symplectic_det hγ)
  refine w631714 γ w891441
    (fun i j => ∑ b, ∑ a, ‖(Q * E⁻¹) i a‖ * ‖(E * Q⁻¹) b j‖) fun k i j => ?_
  have hk : (γ ^ k).map (Int.cast : ℤ → ℂ) = Γ ^ k := by
    simpa [w233997] using map_pow (Int.castRingHom ℂ).mapMatrix γ k
  have := w609876 (Q * E⁻¹) (V ^ k) (E * Q⁻¹) (pow_mem hV k) i j
  rw [← w462571 k, ← hk, Matrix.map_apply, Complex.norm_intCast] at this
  exact this

end w439130.w611278

