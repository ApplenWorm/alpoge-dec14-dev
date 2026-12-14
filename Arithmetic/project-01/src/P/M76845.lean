module
public import P.M89264

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

private def w276756 (I : Option (Fin g) → w935068 g M) :
    Matrix (Option (Fin g)) (Option (Fin g)) (MvPolynomial (w043739 g M) ℂ) :=
  Matrix.of fun s t => t.elim (X (Sum.inl (Sum.inr (I s)))) fun j => X (Sum.inr (I s, j))

private def w948181 (I : Option (Fin g) → w935068 g M)
    (b : w935068 g M) (A B : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) :
    MvPolynomial (w043739 g M) ℂ :=
  rename Sum.inl B * (w276756 I).det -
    rename Sum.inl A * X (Sum.inl (Sum.inl b)) ^ 2 * X (Sum.inl (Sum.inr (I none))) ^ (g + 1)

private lemma w260585 (φ : ℂ →+* ℂ) (I : Option (Fin g) → w935068 g M)
    (b : w935068 g M) (A B : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) :
    (w948181 I b A B).map φ = w948181 I b (A.map φ) (B.map φ) := by
  have hN : (map φ).mapMatrix (w276756 (M := M) I) = w276756 I := by
    ext s t
    cases t <;> simp [w276756]
  simp only [w948181, map_sub, map_mul, map_pow, map_X, map_rename,
    RingHom.map_det, hN]

private lemma w871950 (x : w043739 g M → ℂ)
    (I : Option (Fin g) → w935068 g M) :
    eval x (w276756 I).det = (Matrix.of fun s t : Option (Fin g) =>
      t.elim (x (Sum.inl (Sum.inr (I s)))) fun j => x (Sum.inr (I s, j))).det := by
  rw [RingHom.map_det]
  congr 1
  ext s t
  cases t <;> simp [w276756]

private lemma w061030 (x : w043739 g M → ℂ)
    (I : Option (Fin g) → w935068 g M) (b : w935068 g M)
    (A B : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) :
    eval x (w948181 I b A B) =
      eval (x ∘ Sum.inl) B * (Matrix.of fun s t : Option (Fin g) =>
        t.elim (x (Sum.inl (Sum.inr (I s)))) fun j => x (Sum.inr (I s, j))).det -
      eval (x ∘ Sum.inl) A * x (Sum.inl (Sum.inl b)) ^ 2 *
        x (Sum.inl (Sum.inr (I none))) ^ (g + 1) := by
  simp [w948181, eval_rename, w871950]

private lemma w406843 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → w935068 g M) :
    w938599 M τ z I = (2 * Real.pi * Complex.I) ^ g * (Matrix.of fun s t : Option (Fin g) =>
      t.elim (w304546 M τ z (I s)) fun j => w645936 M τ z (I s) j).det := by
  let N : Matrix (Option (Fin g)) (Option (Fin g)) ℂ := Matrix.of fun s t =>
    t.elim (w304546 M τ z (I s)) fun j => w645936 M τ z (I s) j
  let v : Option (Fin g) → ℂ := fun t => t.elim 1 fun _ => 2 * Real.pi * Complex.I
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have w573381 : ∏ t, v t = (2 * Real.pi * Complex.I) ^ g := by simp [v, Fintype.prod_option]
  have w513829 : w938599 M τ z I = (Matrix.of fun s t => v t * N s t).det := by
    rw [w938599]
    congr 1
    ext s t
    cases t with
    | none => simp [v, N]
    | some j =>
      simp only [Matrix.of_apply, Option.elim, v, N, w645936]
      field_simp
  rw [w513829, Matrix.det_mul_row, w573381]

private lemma w160870 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (σ : w935068 g M ≃ w935068 g M) (ε : w935068 g M → ℂ)
    (I : Option (Fin g) → w935068 g M) :
    (∏ s, ε (I s)) * w938599 M τ z (σ ∘ I) =
      (2 * Real.pi * Complex.I) ^ g * (Matrix.of fun s t : Option (Fin g) =>
        t.elim (ε (I s) * w304546 M τ z (σ (I s))) fun j =>
          ε (I s) * w645936 M τ z (σ (I s)) j).det := by
  let N : Matrix (Option (Fin g)) (Option (Fin g)) ℂ := Matrix.of fun s t =>
    t.elim (w304546 M τ z (σ (I s))) fun j => w645936 M τ z (σ (I s)) j
  have hT : (Matrix.of fun s t : Option (Fin g) =>
      t.elim (ε (I s) * w304546 M τ z (σ (I s))) fun j =>
        ε (I s) * w645936 M τ z (σ (I s)) j) =
      Matrix.of fun s t => ε (I s) * N s t := by
    ext s t
    cases t <;> simp [N]
  rw [w406843, hT, Matrix.det_mul_column]
  simp only [Function.comp_apply, N]
  ring

private lemma w339236 {I : Option (Fin g) → w935068 g M}
    {b : w935068 g M} {A B : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ}
    (h : w169616 M I b A B) (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : w137641 τ)
    (z : Fin g → ℂ) : eval (w170417 M τ z) (w948181 I b A B) = 0 := by
  have h2 : (2 * Real.pi * Complex.I : ℂ) ^ g ≠ 0 :=
    pow_ne_zero _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  have w445545 := h τ hτ z
  rw [w406843] at w445545
  rw [w061030]
  apply mul_left_cancel₀ h2
  simp only [w170417, Function.comp_def, Sum.elim_inl, Sum.elim_inr, w200916,
    w667951] at w445545 ⊢
  linear_combination w445545

theorem w286071 : w051564 := by
  intro g M hM w560890 φ k hk hφ σ hσ I b A B _ _ hAB τ' hτ' z
  have w573381 := w560890 φ k hk hφ σ hσ (w948181 I b A B)
    (w339236 hAB) τ' hτ' z
  rw [w260585, w061030] at w573381
  rw [w160870]
  simp only [w709934, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
    w039096] at w573381 ⊢
  linear_combination (2 * Real.pi * Complex.I) ^ g * w573381
private lemma w661540 {g M : ℕ} (hM : 0 < M) (w354342 : w302764 g M)
    (w119982 : w807343 g M) (huniq : w574196 g)
    (Q : MvPolynomial (w043739 g M) ℂ)
    (hQ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∀ z, eval (w170417 M τ z) Q = 0)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : w800728 Q A v = 0 := by
  have hD : 0 < M ^ 2 := pow_pos hM 2
  have h := huniq (M ^ 2) (fun w294945 => w800728 Q w294945.1 w294945.2) hD ?_ ?_
  · exact congrFun h (A, v)
  · intro w294945 hAv
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hAv
    exact (w119982 hM m w294945.1 w294945.2).2 (right_ne_zero_of_mul hm)
  · intro τ z hτ
    obtain ⟨hs, hsum⟩ := w354342 hM Q τ z hτ
    rw [hQ τ hτ z] at hsum
    exact ⟨hs, hsum⟩

theorem w726646 : w566927 := by
  intro g M hM w354342 w119982 huniq w895881 φ k hk hφ σ hσ Q hQ τ' hτ' z
  have h := w895881 φ k hk hφ σ hσ Q τ' z hτ'
  simp only [w661540 hM w354342 w119982 huniq Q hQ, map_zero, zero_mul] at h
  exact h.unique hasSum_zero

end w439130.w611278
