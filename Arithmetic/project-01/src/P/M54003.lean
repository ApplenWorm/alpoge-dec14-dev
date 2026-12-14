module
public import P.M48087

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

def w210493 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℝ :=
  let C := γ.toBlocks₂₁.map ((↑) : ℤ → ℝ)
  let D := γ.toBlocks₂₂.map ((↑) : ℤ → ℝ)
  let X := τ.map Complex.re
  let Y := τ.map Complex.im
  (C * X + D) * Y⁻¹ * (C * X + D)ᵀ + C * Y * Cᵀ

theorem w559494 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ = γ.toBlocks₂₂ * γ.toBlocks₂₁ᵀ := by
  have h := SymplecticGroup.transpose_mem hγ
  rw [← fromBlocks_toBlocks γ, fromBlocks_transpose, SymplecticGroup.fromBlocks_mem_iff] at h
  simpa using h.2.1

private lemma w251468 (P : Matrix (Fin g) (Fin g) ℝ) :
    (P.map ((↑) : ℝ → ℂ))ᴴ = Pᵀ.map ((↑) : ℝ → ℂ) := by
  ext i j
  simp [conjTranspose_apply]

theorem w162768 {C D X Y : Matrix (Fin g) (Fin g) ℝ} (hX : Xᵀ = X)
    (hY : Yᵀ = Y) (w251464 : IsUnit Y.det) (hCD : C * Dᵀ = D * Cᵀ) :
    ((C * X + D).map ((↑) : ℝ → ℂ) + I • (C * Y).map ((↑) : ℝ → ℂ)) * Y⁻¹.map ((↑) : ℝ → ℂ) *
        ((C * X + D).map ((↑) : ℝ → ℂ) + I • (C * Y).map ((↑) : ℝ → ℂ))ᴴ =
      ((C * X + D) * Y⁻¹ * (C * X + D)ᵀ + C * Y * Cᵀ).map ((↑) : ℝ → ℂ) := by
  set P := C * X + D with hP
  have h1 : C * Y * Y⁻¹ * (C * Y)ᵀ = C * Y * Cᵀ := by
    rw [Matrix.mul_assoc C Y, mul_nonsing_inv Y w251464, Matrix.mul_one, transpose_mul, hY, ← Matrix.mul_assoc]
  have h2 : C * Y * Y⁻¹ * Pᵀ = P * Y⁻¹ * (C * Y)ᵀ := by
    rw [Matrix.mul_assoc C Y, mul_nonsing_inv Y w251464, Matrix.mul_one, transpose_mul, hY,
      Matrix.mul_assoc P, ← Matrix.mul_assoc Y⁻¹ Y, nonsing_inv_mul Y w251464, Matrix.one_mul, hP, transpose_add, transpose_mul,
      hX, Matrix.mul_add, Matrix.add_mul, hCD, Matrix.mul_assoc]
  let f := (Complex.ofRealHom : ℝ →+* ℂ).mapMatrix (m := Fin g)
  have hf : ∀ A : Matrix (Fin g) (Fin g) ℝ, A.map ((↑) : ℝ → ℂ) = f A := fun _ => rfl
  rw [conjTranspose_add, conjTranspose_smul, w251468, w251468]
  simp only [hf, star_def, conj_I]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, ← map_mul, map_add, h1, h2]
  simp only [smul_add, smul_smul, neg_smul, one_smul, I_mul_I, neg_mul, neg_neg]
  abel

private lemma w109869 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    w834333 γ τ =
      (γ.toBlocks₂₁.map ((↑) : ℤ → ℝ) * τ.map Complex.re + γ.toBlocks₂₂.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) +
        I • (γ.toBlocks₂₁.map ((↑) : ℤ → ℝ) * τ.map Complex.im).map ((↑) : ℝ → ℂ) := by
  let f := (Complex.ofRealHom : ℝ →+* ℂ).mapMatrix (m := Fin g)
  have hf : ∀ A : Matrix (Fin g) (Fin g) ℝ, A.map ((↑) : ℝ → ℂ) = f A := fun _ => rfl
  simp only [hf, map_add, map_mul]
  have hC : f (γ.toBlocks₂₁.map ((↑) : ℤ → ℝ)) = γ.toBlocks₂₁.map ((↑) : ℤ → ℂ) := by
    ext i j; simp [f]
  have hD : f (γ.toBlocks₂₂.map ((↑) : ℤ → ℝ)) = γ.toBlocks₂₂.map ((↑) : ℤ → ℂ) := by
    ext i j; simp [f]
  have hτ : f (τ.map Complex.re) + I • f (τ.map Complex.im) = τ := by
    ext i j; simp [f, mul_comm I, Complex.re_add_im]
  rw [hC, hD, ← hτ, w834333, Matrix.mul_add, Matrix.mul_smul, hτ]
  abel

theorem w264100 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) :
    ‖(w834333 γ τ).det‖ ^ 2 = (τ.map Complex.im).det * (w210493 γ τ).det := by
  obtain ⟨hsymm, hpos⟩ := hτ
  have hX : (τ.map Complex.re)ᵀ = τ.map Complex.re := by rw [← transpose_map, hsymm.eq]
  have hY : (τ.map Complex.im)ᵀ = τ.map Complex.im := by rw [← transpose_map, hsymm.eq]
  have w853981 := hpos.det_pos
  have w251464 : IsUnit (τ.map Complex.im).det := w853981.ne'.isUnit
  have hCD : γ.toBlocks₂₁.map ((↑) : ℤ → ℝ) * (γ.toBlocks₂₂.map ((↑) : ℤ → ℝ))ᵀ =
      γ.toBlocks₂₂.map ((↑) : ℤ → ℝ) * (γ.toBlocks₂₁.map ((↑) : ℤ → ℝ))ᵀ := by
    have := congrArg (Int.castRingHom ℝ).mapMatrix (w559494 hγ)
    rw [map_mul, map_mul] at this
    simpa [transpose_map] using this
  have hG := congrArg det (w162768 hX hY w251464 hCD)
  rw [← w109869] at hG
  rw [det_mul, det_mul, det_conjTranspose] at hG
  have w557112 : ∀ A : Matrix (Fin g) (Fin g) ℝ, (A.map ((↑) : ℝ → ℂ)).det = ((A.det : ℝ) : ℂ) :=
    fun A => (Complex.ofRealHom.map_det A).symm
  rw [w557112, w557112, det_nonsing_inv, Ring.inverse_eq_inv'] at hG
  have w713276 : (((τ.map Complex.im).det : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr w853981.ne'
  apply Complex.ofReal_injective
  rw [ofReal_pow, ← mul_conj', ofReal_mul]
  unfold w210493
  rw [← hG, ofReal_inv]
  field_simp
  rfl

end w439130.w611278
