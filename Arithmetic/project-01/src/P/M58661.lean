import P.M21994

namespace w588922

open Matrix

variable {R : Type} [Ring R] [StarRing R] {ι : Type} [Fintype ι] [DecidableEq ι] {τ : R →+ ℤ} {N d d' : ℕ}

theorem w574526.v831783 {ι' : Type} [Fintype ι'] [DecidableEq ι'] (h : w574526 R ι N) (e : ι' ≃ ι) : w574526 R ι' N := by
  intro F hF
  have key : ∀ k, w818809 ((F k).submatrix e.symm e.symm) := fun k => by
    obtain ⟨h1, h2, d, γ, hd, h3⟩ := hF k
    refine ⟨h1.map (reindexRingEquiv R e), ?_, d, γ.submatrix e.symm e.symm, hd, ?_⟩
    · rw [conjTranspose_submatrix, h2]
    · rw [conjTranspose_submatrix, submatrix_mul_equiv, ← h3]
      exact Matrix.ext fun _ _ => rfl
  obtain ⟨a, b, hab, U, hU⟩ := h _ key
  refine ⟨a, b, hab, U.submatrix e e, ?_⟩
  have h1 : ∀ k, F k = ((F k).submatrix e.symm e.symm).submatrix e e := fun k => by simp
  rw [h1 b, ← hU, ← submatrix_mul_equiv _ _ e e e, ← submatrix_mul_equiv _ _ e e e, ← h1 a, conjTranspose_submatrix]

theorem w574526.w256751 [IsAddTorsionFree R] (h : w574526 R ι N) {d : Fin (N + 1) → ℕ} (hd : ∀ k, d k ≠ 0)
    {γ g s s' : Fin (N + 1) → Matrix ι ι R} (h₁ : ∀ k, γ k * g k = d k • (1 : Matrix ι ι R))
    (h₂ : ∀ k, g k * γ k = d k • (1 : Matrix ι ι R)) (h₃ : ∀ k, (γ k)ᴴ * γ k = d k • s k)
    (h₄ : ∀ k, g k * (g k)ᴴ = d k • s' k) :
    ∃ a b, a ≠ b ∧ ∃ v : Matrix ι ι R, (γ a * v)ᴴ * (γ a * v) = (d a * d b) • (1 : Matrix ι ι R) := by
  have hc : ∀ k (x y : Matrix ι ι R), d k • x = d k • y → x = y := fun k x y hxy =>
    nsmul_right_injective (M := ι → ι → R) (hd k) hxy
  have h₁' : ∀ k, (g k)ᴴ * (γ k)ᴴ = d k • (1 : Matrix ι ι R) := fun k => by
    rw [← conjTranspose_mul, h₁, conjTranspose_nsmul, conjTranspose_one]
  have h₂' : ∀ k, (γ k)ᴴ * (g k)ᴴ = d k • (1 : Matrix ι ι R) := fun k => by
    rw [← conjTranspose_mul, h₂, conjTranspose_nsmul, conjTranspose_one]
  obtain ⟨a, b, hab, U, hU⟩ := h s fun k => by
    refine ⟨⟨⟨s k, s' k, hc k _ _ (hc k _ _ ?_), hc k _ _ (hc k _ _ ?_)⟩, rfl⟩, hc k _ _ ?_, d k, γ k, hd k, (h₃ k).symm⟩
    · rw [← mul_smul_comm, ← smul_mul_assoc, ← h₃, ← h₄, mul_assoc, ← mul_assoc (γ k), h₁, smul_one_mul, mul_smul_comm,
        h₂']
    · rw [← mul_smul_comm, ← smul_mul_assoc, ← h₃, ← h₄, mul_assoc, ← mul_assoc (g k)ᴴ, h₁', smul_one_mul, mul_smul_comm,
        h₂]
    · rw [← conjTranspose_nsmul, ← h₃, conjTranspose_mul, conjTranspose_conjTranspose]
  have e : ∀ k (x : Matrix ι ι R), (γ k * x)ᴴ * (γ k * x) = d k • (xᴴ * s k * x) := fun k x => by
    rw [conjTranspose_mul, mul_assoc, ← mul_assoc (γ k)ᴴ, h₃, smul_mul_assoc, mul_smul_comm, mul_assoc]
  refine ⟨a, b, hab, U * g b, ?_⟩
  have e' : (g b)ᴴ * s b * g b = d b • (1 : Matrix ι ι R) := hc b _ _ <| by
    rw [← e, h₁, conjTranspose_nsmul, conjTranspose_one, smul_one_mul]
  rw [e, mul_smul, ← e', ← hU, conjTranspose_mul]
  simp only [mul_assoc]

theorem w807944 {b : ℕ} (hd : d = 4 * b ^ 2 + 1) {σ : Matrix ι ι R} (hσ : σᴴ = -σ) :
    ∃ γ g s s' : Matrix (ι ⊕ ι) (ι ⊕ ι) R, γ * g = d • (1 : Matrix _ _ R) ∧ g * γ = d • (1 : Matrix _ _ R) ∧
      γᴴ * γ = d • s ∧ g * gᴴ = d • s' ∧ ∃ k k' : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ, k' * k = 1 ∧
        k.map (Int.cast : ℤ → R) * γ = fromBlocks 1 0 σ (d • (1 : Matrix ι ι R)) := by
  refine ⟨fromBlocks (1 + b • σ) ((b * d) • 1) ((2 * b) • 1 + (1 + 2 * b ^ 2) • σ) (((1 + 2 * b ^ 2) * d) • 1),
    fromBlocks (((1 + 2 * b ^ 2) * d) • 1) (-((b * d) • 1)) (-((2 * b) • 1 + (1 + 2 * b ^ 2) • σ)) (1 + b • σ),
    fromBlocks (1 - (b ^ 2 + 1) • (σ * σ)) ((b * (d + 2)) • 1 - (d * (b ^ 2 + 1)) • σ)
      ((b * (d + 2)) • 1 + (d * (b ^ 2 + 1)) • σ) ((d * (b ^ 2 + 1) * d) • 1),
    fromBlocks ((d * (b ^ 2 + 1) * d) • 1) ((d * (b ^ 2 + 1)) • σ - (b * (d + 2)) • 1)
      (-((b * (d + 2)) • 1 + (d * (b ^ 2 + 1)) • σ)) (1 - (b ^ 2 + 1) • (σ * σ)), ?_, ?_, ?_, ?_,
    fromBlocks ((1 + 2 * b ^ 2) • 1) (-(b • 1)) (-((2 * b) • 1)) 1,
    fromBlocks 1 (b • 1) ((2 * b) • 1) ((1 + 2 * b ^ 2) • 1), ?_, ?_⟩
  rotate_right
  · have e : ∀ n : ℕ, (n • (1 : Matrix ι ι ℤ)).map (Int.cast : ℤ → R) = n • (1 : Matrix ι ι R) := fun n =>
      (map_nsmul (Int.castRingHom R).mapMatrix n 1).trans (by rw [map_one])
    rw [fromBlocks_map, Matrix.map_neg _ Int.cast_neg, Matrix.map_neg _ Int.cast_neg, e, e, e,
      Matrix.map_one _ Int.cast_zero Int.cast_one]
    simp only [fromBlocks_multiply, fromBlocks_inj, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, neg_mul, hd]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> module
  all_goals
    simp only [← fromBlocks_one (l := ι) (m := ι), fromBlocks_smul, fromBlocks_conjTranspose, conjTranspose_add,
      conjTranspose_neg, conjTranspose_nsmul, conjTranspose_one, hσ, fromBlocks_multiply, fromBlocks_inj, mul_add, add_mul,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg, hd]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> module

theorem w574526.w180192 [IsAddTorsionFree R] (h : w574526 R (ι ⊕ ι) N) {d b : Fin (N + 1) → ℕ}
    (hd : ∀ k, d k = 4 * b k ^ 2 + 1) {σ : Matrix ι ι R} (hσ : σᴴ = -σ) :
    ∃ a a', a ≠ a' ∧ ∃ u, w374764 σ (d a) (d a') u := by
  choose γ g s s' h₁ h₂ h₃ h₄ k k' hk hγ using fun a => w807944 (hd a) hσ
  obtain ⟨a, a', ha, v, w573381⟩ := h.w256751 (fun a => by rw [hd]; omega) h₁ h₂ h₃ h₄
  refine ⟨a, a', ha, _, w573381, k a, k' a, v.toRows₂, hk a, ?_⟩
  rw [← Matrix.mul_assoc, hγ, ← fromRows_toRows v, fromBlocks_mul_fromRows]
  simp only [toRows₁_fromRows, toRows₂_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.smul_mul]

end w588922
