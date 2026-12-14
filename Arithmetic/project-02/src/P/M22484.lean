import P.M04187

namespace w439130.V.w121505.w452515
open Matrix

variable {F : Type} [Field F]

def w270753 {ρ σ X : Type} (x : X → F) (R : Matrix ρ X F) (I : σ → X) : Matrix ρ σ F :=
  Matrix.of fun i t => R i (I t) / x (I t)

private lemma w703070 {ρ τ σ X : Type} [Fintype τ] (x : X → F) (M : Matrix ρ τ F) (N : Matrix τ X F)
    (I : σ → X) : w270753 x (M * N) I = M * w270753 x N I := by
  ext i t
  simp [w270753, Matrix.mul_apply, Finset.sum_div, mul_div_assoc]

theorem w966508 {ι : Type} [Fintype ι] [DecidableEq ι] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)
    (M : Matrix ι ι F) (R : ι → ℝ) (h : ∀ i j, w (M i j) ≤ R i) : w M.det ≤ ∏ i, R i := by
  rw [Matrix.det_apply]
  obtain ⟨p, -, hp⟩ := hw.finset_image_add_of_nonempty
    (fun p : Equiv.Perm ι => Equiv.Perm.sign p • ∏ i, M (p i) i) Finset.univ_nonempty
  refine hp.trans ?_
  have hs : w (Equiv.Perm.sign p • ∏ i, M (p i) i) = w (∏ i, M (p i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [h]
  rw [hs, map_prod]
  calc ∏ i, w (M (p i) i) ≤ ∏ i, R (p i) :=
        Finset.prod_le_prod₀ (fun i _ => w.nonneg _) fun i _ => h _ _
    _ = ∏ i, R i := Equiv.prod_comp p R

theorem w507460 {σ X κ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] {s : ℕ} (x : X → F)
    (V : Matrix σ X F) (T : Matrix (Fin s ⊕ κ) σ F) (D : Matrix (Fin s) (Fin s) F) (Y : Matrix κ (Fin s) F)
    (e : σ ≃ Fin s ⊕ κ) (I : σ → X) :
    ((w270753 x ((Matrix.fromBlocks 1 0 Y 1 : Matrix (Fin s ⊕ κ) (Fin s ⊕ κ) F) *
      ((Matrix.fromBlocks D 0 0 1 : Matrix (Fin s ⊕ κ) (Fin s ⊕ κ) F) * T * V)) I).submatrix e id).det =
      D.det * (T.submatrix e id).det * w439130.V.w618655.w015344 x V I := by
  have hsub : ∀ (A : Matrix (Fin s ⊕ κ) σ F) (C : Matrix σ σ F),
      (A * C).submatrix e id = A.submatrix e id * C := fun A C => by
    ext i j; simp [Matrix.mul_apply]
  rw [w703070, Matrix.mul_assoc, w703070, w703070, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hsub,
    Matrix.det_mul, ← Matrix.submatrix_mul_equiv _ _ e e id, Matrix.det_mul, Matrix.det_submatrix_equiv_self, Matrix.det_mul,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂]
  simp [w439130.V.w618655.w015344, w270753]

theorem w648666 {σ X κ : Type} [Fintype σ] [Fintype κ] [DecidableEq κ] {s : ℕ} (V : Matrix σ X F)
    (T : Matrix (Fin s ⊕ κ) σ F) (D : Matrix (Fin s) (Fin s) F) (Y : Matrix κ (Fin s) F) (a : Fin s) :
    ((Matrix.fromBlocks 1 0 Y 1 : Matrix (Fin s ⊕ κ) (Fin s ⊕ κ) F) *
      ((Matrix.fromBlocks D 0 0 1 : Matrix (Fin s ⊕ κ) (Fin s ⊕ κ) F) * T * V)) (.inl a) = (D * (T.submatrix .inl id * V)) a := by
  rw [Matrix.mul_assoc (Matrix.fromBlocks D 0 0 1)]
  ext j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem w577081 {σ X κ : Type} [Fintype σ] [Fintype κ] [DecidableEq κ] {s : ℕ} (V : Matrix σ X F)
    (T : Matrix (Fin s ⊕ κ) σ F) (D : Matrix (Fin s) (Fin s) F) (Y : Matrix κ (Fin s) F) (c : κ) :
    ((Matrix.fromBlocks 1 0 Y 1 : Matrix (Fin s ⊕ κ) (Fin s ⊕ κ) F) *
      ((Matrix.fromBlocks D 0 0 1 : Matrix (Fin s ⊕ κ) (Fin s ⊕ κ) F) * T * V)) (.inr c) =
      (T * V) (.inr c) + Y c ᵥ* (D * (T.submatrix .inl id * V)) := by
  rw [Matrix.mul_assoc (Matrix.fromBlocks D 0 0 1)]
  ext j
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Matrix.one_apply, add_comm]

end w439130.V.w121505.w452515
