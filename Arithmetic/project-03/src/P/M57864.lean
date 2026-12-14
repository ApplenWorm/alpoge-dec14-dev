module
public import P.M48005

public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

private theorem w454016 (X : Matrix (Fin g) (Fin g) ℤ) (v : Fin g → ℤ) :
    w905737 (X *ᵥ v) = X.map (Int.cast : ℤ → ℂ) *ᵥ w905737 v := by
  ext i
  simp [w905737, mulVec, dotProduct]

private theorem w874886 (u v : Fin g → ℤ) :
    w905737 (u + v) = w905737 u + w905737 v := by
  ext i
  simp [w905737]

private theorem w050937 (u v : Fin g → ℤ) :
    w905737 (u - v) = w905737 u - w905737 v := by
  ext i
  simp [w905737]

private theorem w178458 (u : Fin g → ℤ) : w905737 (-u) = -w905737 u := by
  ext i
  simp [w905737]

private theorem w324327 (u v : Fin g → ℤ) :
    w905737 u ⬝ᵥ w905737 v = ((u ⬝ᵥ v : ℤ) : ℂ) := by
  simp [w905737, dotProduct]

private theorem w137344 (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X * Y).map (Int.cast : ℤ → ℂ) = X.map (Int.cast : ℤ → ℂ) * Y.map (Int.cast : ℤ → ℂ) :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

private theorem w578583 {X Y : Matrix (Fin g) (Fin g) ℤ} (h : X = Y) :
    X.map (Int.cast : ℤ → ℂ) = Y.map (Int.cast : ℤ → ℂ) := by
  rw [h]

private theorem w339643 {R : Type*} [CommRing R]
    (A C : Matrix (Fin g) (Fin g) R) (x y : Fin g → R) :
    (A *ᵥ x) ⬝ᵥ (C *ᵥ y) = x ⬝ᵥ (Aᵀ * C) *ᵥ y := by
  rw [dotProduct_mulVec x, ← vecMul_vecMul, vecMul_transpose, dotProduct_mulVec]

private theorem w214986 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (γ.toBlocks₁₁ᵀ * γ.toBlocks₂₁ = γ.toBlocks₂₁ᵀ * γ.toBlocks₁₁ ∧
      γ.toBlocks₁₂ᵀ * γ.toBlocks₂₂ = γ.toBlocks₂₂ᵀ * γ.toBlocks₁₂ ∧
      γ.toBlocks₁₁ᵀ * γ.toBlocks₂₂ - γ.toBlocks₂₁ᵀ * γ.toBlocks₁₂ = 1) ∧
    (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ = γ.toBlocks₁₂ * γ.toBlocks₁₁ᵀ ∧
      γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ = γ.toBlocks₂₂ * γ.toBlocks₂₁ᵀ ∧
      γ.toBlocks₁₁ * γ.toBlocks₂₂ᵀ - γ.toBlocks₁₂ * γ.toBlocks₂₁ᵀ = 1) := by
  have h₁ := hγ
  have h₂ := SymplecticGroup.transpose_mem hγ
  rw [← fromBlocks_toBlocks γ] at h₁ h₂
  rw [fromBlocks_transpose] at h₂
  rw [SymplecticGroup.fromBlocks_mem_iff] at h₁ h₂
  simp only [transpose_transpose] at h₂
  exact ⟨h₁, h₂⟩

private theorem w766035 {A B C D : Matrix (Fin g) (Fin g) ℂ}
    (hAC : Aᵀ * C = Cᵀ * A) (hBD : Bᵀ * D = Dᵀ * B) (hAD : Aᵀ * D - Cᵀ * B = 1)
    (σ τ : Matrix (Fin g) (Fin g) ℂ) :
    (σ * Cᵀ + Dᵀ) * (A * τ + B) - (σ * Aᵀ + Bᵀ) * (C * τ + D) = τ - σ := by
  have hDA : Dᵀ * A - Bᵀ * C = 1 := by
    simpa [transpose_sub, transpose_mul] using congrArg transpose hAD
  have e : (σ * Cᵀ + Dᵀ) * (A * τ + B) - (σ * Aᵀ + Bᵀ) * (C * τ + D) - (τ - σ) =
      σ * (Cᵀ * A - Aᵀ * C) * τ + σ * (1 - (Aᵀ * D - Cᵀ * B)) +
        (Dᵀ * A - Bᵀ * C - 1) * τ + (Dᵀ * B - Bᵀ * D) := by
    noncomm_ring
  rw [hAC, hAD, hDA, hBD] at e
  simpa [sub_eq_zero] using e

private theorem w935038 (Y : Matrix (Fin g) (Fin g) ℝ) (v : Fin g → ℂ) :
    (star v ⬝ᵥ Y.map (fun t : ℝ => (t : ℂ)) *ᵥ v).re =
      (fun i => (v i).re) ⬝ᵥ Y *ᵥ (fun i => (v i).re) +
        (fun i => (v i).im) ⬝ᵥ Y *ᵥ (fun i => (v i).im) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.mul_im]

private theorem w162660 {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef)
    {v : Fin g → ℂ} (w573381 : v ≠ 0) : star v ⬝ᵥ Y.map (fun t : ℝ => (t : ℂ)) *ᵥ v ≠ 0 := by
  intro h
  have w795422 := w935038 Y v
  rw [h, Complex.zero_re] at w795422
  have hx := hY.posSemidef.dotProduct_mulVec_nonneg (fun i => (v i).re)
  have hy := hY.posSemidef.dotProduct_mulVec_nonneg (fun i => (v i).im)
  simp only [star_trivial] at hx hy
  by_cases hxz : (fun i => (v i).re) = 0
  · have hyz : (fun i => (v i).im) ≠ 0 := by
      intro hyz
      apply w573381
      funext i
      apply Complex.ext
      · simpa using congrFun hxz i
      · simpa using congrFun hyz i
    have := hY.dotProduct_mulVec_pos hyz
    simp only [star_trivial] at this
    linarith
  · have := hY.dotProduct_mulVec_pos hxz
    simp only [star_trivial] at this
    linarith

private theorem w399459 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    τ - τᴴ = (2 * I) • (τ.map Complex.im).map (fun t : ℝ => (t : ℂ)) := by
  ext i j
  have hij : τ j i = τ i j := by
    simpa using congrFun (congrFun hτ i) j
  simp only [Matrix.sub_apply, conjTranspose_apply, hij, Matrix.smul_apply, map_apply,
    smul_eq_mul]
  apply Complex.ext <;> simp; ring

private theorem w583115 (X : Matrix (Fin g) (Fin g) ℤ) :
    (X.map (Int.cast : ℤ → ℂ))ᴴ = (X.map (Int.cast : ℤ → ℂ))ᵀ := by
  ext i j
  simp [conjTranspose_apply]

private theorem w739176 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) :
    (w072645 γ τ).det ≠ 0 := by
  obtain ⟨⟨hAC, hBD, hAD⟩, -⟩ := w214986 hγ
  intro h
  obtain ⟨v, w573381, w715335⟩ := exists_mulVec_eq_zero_iff.mpr h
  set A := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ)
  set B := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ)
  set C := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ)
  set D := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ)
  have w061022 : Aᵀ * C = Cᵀ * A := by
    simpa [A, C, w137344, transpose_map] using w578583 hAC
  have w111776 : Bᵀ * D = Dᵀ * B := by
    simpa [B, D, w137344, transpose_map] using w578583 hBD
  have w956976 : Aᵀ * D - Cᵀ * B = 1 := by
    simpa [A, B, C, D, w137344, transpose_map, Matrix.map_sub] using w578583 hAD
  have hQ : w072645 γ τ = C * τ + D := rfl
  have w465117 : (C * τ + D)ᴴ = τᴴ * Cᵀ + Dᵀ := by
    rw [conjTranspose_add, conjTranspose_mul, w583115, w583115]
  have w550723 : (A * τ + B)ᴴ = τᴴ * Aᵀ + Bᵀ := by
    rw [conjTranspose_add, conjTranspose_mul, w583115, w583115]
  have key := w766035 w061022 w111776 w956976 τᴴ τ
  rw [← w465117, ← w550723] at key
  rw [hQ] at w715335
  have h0 : star v ⬝ᵥ (τ - τᴴ) *ᵥ v = 0 := by
    rw [← key, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, w715335, mulVec_zero,
      dotProduct_zero, sub_zero, dotProduct_mulVec, ← star_mulVec, w715335, star_zero, zero_dotProduct]
  rw [w399459 hτ.1, smul_mulVec, dotProduct_smul, smul_eq_mul] at h0
  have w310647 : (2 * I : ℂ) ≠ 0 := by simp
  exact w162660 hτ.2 w573381 ((mul_eq_zero.mp h0).resolve_left w310647)

private def w130967 (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (v z : Fin g → ℂ) : ℂ :=
  -(Real.pi * I * a * (v ⬝ᵥ τ *ᵥ v)) - 2 * Real.pi * I * a * (v ⬝ᵥ z)

private def w885158 (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ) : Prop :=
  ∀ (m₁ m₂ : Fin g → ℤ) (z : Fin g → ℂ),
    f (z + (w905737 m₁ + τ *ᵥ w905737 m₂)) =
      exp (w130967 a τ (w905737 m₂) z) * f z

private theorem w540372 (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (f : (Fin g → ℂ) → ℂ) : w182735 a τ f ↔ Differentiable ℂ f ∧ w885158 a τ f := by
  have h0 : w905737 (0 : Fin g → ℤ) = 0 := by
    ext i
    simp [w905737]
  refine ⟨fun ⟨hd, hf⟩ => ⟨hd, fun m₁ m₂ z => ?_⟩, fun ⟨hd, hf⟩ => ⟨hd, fun m z => ⟨?_, ?_⟩⟩⟩
  · rw [show z + (w905737 m₁ + τ *ᵥ w905737 m₂) = z + τ *ᵥ w905737 m₂ + w905737 m₁ by
      abel, (hf m₁ _).1, (hf m₂ z).2]
    rfl
  · simpa [h0, w130967] using hf m 0 z
  · simpa [h0, w130967] using hf 0 m z

private theorem w426834 {a : ℕ} {τ τ' M : Matrix (Fin g) (Fin g) ℂ}
    {ε : Fin g → ℂ} {q : (Fin g → ℂ) → ℂ} (A B C D : Matrix (Fin g) (Fin g) ℤ)
    (hM : ∀ m₁ m₂ : Fin g → ℤ, M *ᵥ (w905737 m₁ + τ *ᵥ w905737 m₂) =
      w905737 (A *ᵥ m₁ - B *ᵥ m₂) + τ' *ᵥ w905737 (-(C *ᵥ m₁) + D *ᵥ m₂))
    (w354342 : ∀ (m₁ m₂ : Fin g → ℤ) (z : Fin g → ℂ),
      exp (a * q (z + (w905737 m₁ + τ *ᵥ w905737 m₂))) *
          exp (w130967 a τ' (w905737 (-(C *ᵥ m₁) + D *ᵥ m₂)) (M *ᵥ z + ε)) =
        exp (w130967 a τ (w905737 m₂) z) * exp (a * q z))
    (hsurj : ∀ n₁ n₂ : Fin g → ℤ, ∃ m₁ m₂ : Fin g → ℤ,
      A *ᵥ m₁ - B *ᵥ m₂ = n₁ ∧ -(C *ᵥ m₁) + D *ᵥ m₂ = n₂)
    (hinv : ∀ w, ∃ z, M *ᵥ z + ε = w) (f : (Fin g → ℂ) → ℂ) :
    w885158 a τ' f ↔ w885158 a τ (fun z => exp (a * q z) * f (M *ᵥ z + ε)) := by
  have hshift : ∀ (m₁ m₂ : Fin g → ℤ) (z : Fin g → ℂ),
      M *ᵥ (z + (w905737 m₁ + τ *ᵥ w905737 m₂)) + ε = M *ᵥ z + ε +
        (w905737 (A *ᵥ m₁ - B *ᵥ m₂) + τ' *ᵥ w905737 (-(C *ᵥ m₁) + D *ᵥ m₂)) := by
    intro m₁ m₂ z
    rw [mulVec_add, hM]
    abel
  constructor
  · intro hf m₁ m₂ z
    simp only
    rw [hshift, hf, ← mul_assoc, w354342, mul_assoc]
  · intro hF n₁ n₂ w
    obtain ⟨m₁, m₂, rfl, rfl⟩ := hsurj n₁ n₂
    obtain ⟨z, rfl⟩ := hinv w
    have h := hF m₁ m₂ z
    simp only at h
    rw [hshift, ← mul_assoc, ← w354342, mul_assoc] at h
    exact mul_left_cancel₀ (exp_ne_zero _) h

private theorem w024714 {R : Type*} [CommRing R] (X : Matrix (Fin g) (Fin g) R)
    (x y : Fin g → R) : x ⬝ᵥ X *ᵥ y = y ⬝ᵥ Xᵀ *ᵥ x := by
  rw [mulVec_transpose, dotProduct_mulVec, dotProduct_comm]

private theorem w431486 {X : Matrix (Fin g) (Fin g) ℤ} (hX : Xᵀ = X)
    (m : Fin g → ℤ) : ∃ k : ℤ, m ⬝ᵥ X *ᵥ m - (fun i => X i i) ⬝ᵥ m = 2 * k := by
  set U : Matrix (Fin g) (Fin g) ℤ := Matrix.of fun i j => if i < j then X i j else 0
  have hsymm : ∀ i j, X j i = X i j := fun i j => by
    simpa using congrFun (congrFun hX i) j
  have w275956 : X = U + Uᵀ + diagonal (fun i => X i i) := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [U, h, not_lt_of_gt h, h.ne]
    · simp [U]
    · simp [U, h, not_lt_of_gt h, h.ne', hsymm]
  have hUT : m ⬝ᵥ Uᵀ *ᵥ m = m ⬝ᵥ U *ᵥ m := by
    rw [w024714, transpose_transpose]
  have hXm : m ⬝ᵥ X *ᵥ m = 2 * (m ⬝ᵥ U *ᵥ m) + m ⬝ᵥ diagonal (fun i => X i i) *ᵥ m := by
    conv_lhs => rw [w275956]
    rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, hUT]
    ring
  have w286148 : ∀ i, ∃ r : ℤ, m i * (m i - 1) = r + r := fun i => Int.even_mul_pred_self (m i)
  choose r hr using w286148
  have hd : m ⬝ᵥ diagonal (fun i => X i i) *ᵥ m - (fun i => X i i) ⬝ᵥ m =
      2 * ∑ i, X i i * r i := by
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination X i i * hr i
  exact ⟨m ⬝ᵥ U *ᵥ m + ∑ i, X i i * r i, by rw [hXm]; linear_combination hd⟩

private theorem w496132 {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (hAC : Aᵀ * C = Cᵀ * A) (hBD : Bᵀ * D = Dᵀ * B) (hAD : Aᵀ * D - Cᵀ * B = 1)
    (m₁ m₂ : Fin g → ℤ) : ∃ k : ℤ,
      (fun i => (Aᵀ * C) i i) ⬝ᵥ m₁ - (fun i => (Bᵀ * D) i i) ⬝ᵥ m₂ - m₁ ⬝ᵥ m₂ +
        (A *ᵥ m₁ - B *ᵥ m₂) ⬝ᵥ (-(C *ᵥ m₁) + D *ᵥ m₂) = 2 * k := by
  obtain ⟨k₁, hk₁⟩ := w431486 (X := Aᵀ * C)
    (by rw [transpose_mul, transpose_transpose, hAC]) m₁
  obtain ⟨k₂, hk₂⟩ := w431486 (X := Bᵀ * D)
    (by rw [transpose_mul, transpose_transpose, hBD]) m₂
  have hswap : m₂ ⬝ᵥ (Bᵀ * C) *ᵥ m₁ = m₁ ⬝ᵥ (Cᵀ * B) *ᵥ m₂ := by
    rw [w024714, transpose_mul, transpose_transpose]
  have w715418 : m₁ ⬝ᵥ (Aᵀ * D) *ᵥ m₂ = m₁ ⬝ᵥ m₂ + m₁ ⬝ᵥ (Cᵀ * B) *ᵥ m₂ := by
    rw [show Aᵀ * D = 1 + Cᵀ * B by rw [← hAD]; abel, add_mulVec, one_mulVec, dotProduct_add]
  refine ⟨-k₁ - k₂ - (fun i => (Bᵀ * D) i i) ⬝ᵥ m₂ + m₁ ⬝ᵥ (Cᵀ * B) *ᵥ m₂, ?_⟩
  simp only [sub_dotProduct, dotProduct_add, dotProduct_neg, w339643]
  linear_combination -hk₁ + w715418 + hswap - hk₂

private def w465962 (S : Matrix (Fin g) (Fin g) ℂ) (e d z : Fin g → ℂ) : ℂ :=
  -(Real.pi * I * ((z + e) ⬝ᵥ S *ᵥ (z + e))) + Real.pi * I * (d ⬝ᵥ z)

private theorem w493351 {τ τ' S w786328 : Matrix (Fin g) (Fin g) ℂ} (a : ℕ)
    {e d₁ d₂ m₁ m₂ n₁ n₂ : Fin g → ℂ} (z : Fin g → ℂ) (hτ : τᵀ = τ) (hS : Sᵀ = S)
    (w285604 : S *ᵥ (m₁ + τ *ᵥ m₂) = m₂ - w786328 *ᵥ n₂)
    (w138088 : w786328ᵀ *ᵥ (m₁ + τ *ᵥ m₂) = n₁ + τ' *ᵥ n₂)
    (he : e = (1 / 2 : ℂ) • (τ *ᵥ d₁ + d₂)) :
    a * w465962 S e d₁ (z + (m₁ + τ *ᵥ m₂)) +
        w130967 a τ' n₂ (w786328ᵀ *ᵥ (z + e)) =
      w130967 a τ m₂ z + a * w465962 S e d₁ z +
        Real.pi * I * a * (d₁ ⬝ᵥ m₁ - d₂ ⬝ᵥ m₂ - m₁ ⬝ᵥ m₂ + n₁ ⬝ᵥ n₂) := by
  set lam := m₁ + τ *ᵥ m₂ with w605702
  set u := z + e with hu
  set M := w786328ᵀ with hM
  have hQi : ∀ x y, x ⬝ᵥ w786328 *ᵥ y = (M *ᵥ x) ⬝ᵥ y := by
    intro x y
    rw [dotProduct_mulVec, hM, mulVec_transpose]
  have w961691 : ∀ x y, x ⬝ᵥ S *ᵥ y = y ⬝ᵥ S *ᵥ x := by
    intro x y
    rw [w024714, hS]
  have h2 : (z + lam + e) ⬝ᵥ S *ᵥ (z + lam + e) =
      u ⬝ᵥ S *ᵥ u + u ⬝ᵥ S *ᵥ lam + lam ⬝ᵥ S *ᵥ u + lam ⬝ᵥ S *ᵥ lam := by
    rw [show z + lam + e = u + lam by rw [hu]; abel]
    simp only [mulVec_add, dotProduct_add, add_dotProduct]
    ring
  have w033666 : lam ⬝ᵥ S *ᵥ u = u ⬝ᵥ S *ᵥ lam := w961691 _ _
  have w694113 : u ⬝ᵥ S *ᵥ lam = u ⬝ᵥ m₂ - (M *ᵥ u) ⬝ᵥ n₂ := by
    rw [w285604, dotProduct_sub, hQi]
  have w574061 : lam ⬝ᵥ S *ᵥ lam = lam ⬝ᵥ m₂ - (n₁ + τ' *ᵥ n₂) ⬝ᵥ n₂ := by
    rw [w285604, dotProduct_sub, hQi, w138088]
  have w727708 : lam ⬝ᵥ m₂ = m₁ ⬝ᵥ m₂ + (τ *ᵥ m₂) ⬝ᵥ m₂ := by
    rw [w605702, add_dotProduct]
  have w586233 : (n₁ + τ' *ᵥ n₂) ⬝ᵥ n₂ = n₁ ⬝ᵥ n₂ + (τ' *ᵥ n₂) ⬝ᵥ n₂ := add_dotProduct _ _ _
  have w734877 : (τ' *ᵥ n₂) ⬝ᵥ n₂ = n₂ ⬝ᵥ τ' *ᵥ n₂ := dotProduct_comm _ _
  have w089285 : (τ *ᵥ m₂) ⬝ᵥ m₂ = m₂ ⬝ᵥ τ *ᵥ m₂ := dotProduct_comm _ _
  have w934143 : (M *ᵥ u) ⬝ᵥ n₂ = n₂ ⬝ᵥ M *ᵥ u := dotProduct_comm _ _
  have w499652 : d₁ ⬝ᵥ (z + lam) = d₁ ⬝ᵥ z + d₁ ⬝ᵥ m₁ + d₁ ⬝ᵥ τ *ᵥ m₂ := by
    rw [w605702, dotProduct_add, dotProduct_add]
    ring
  have w931234 : u ⬝ᵥ m₂ = z ⬝ᵥ m₂ + e ⬝ᵥ m₂ := add_dotProduct _ _ _
  have w920332 : m₂ ⬝ᵥ z = z ⬝ᵥ m₂ := dotProduct_comm _ _
  have w341140 : e ⬝ᵥ m₂ = (1 / 2 : ℂ) * ((τ *ᵥ d₁) ⬝ᵥ m₂ + d₂ ⬝ᵥ m₂) := by
    rw [he, smul_dotProduct, add_dotProduct, smul_eq_mul]
  have w824796 : (τ *ᵥ d₁) ⬝ᵥ m₂ = d₁ ⬝ᵥ τ *ᵥ m₂ := by
    rw [dotProduct_comm, w024714, hτ]
  unfold w465962 w130967
  set c : ℂ := Real.pi * I * a with hc
  linear_combination (-c) * h2 + (-c) * w033666 + (-2 * c) * w694113 + (-c) * w574061 + (-c) * w727708 + c * w586233 +
    c * w734877 + (-c) * w089285 + (2 * c) * w934143 + c * w499652 + (-2 * c) * w931234 + (2 * c) * w920332 +
    (-2 * c) * w341140 + (-c) * w824796

theorem w004208 : w696175 := by
  intro g γ hγ τ hτ
  obtain ⟨⟨w357371, w760544, w724255⟩, ⟨hAB₀, w162627, w908440⟩⟩ := w214986 hγ
  set A₀ := γ.toBlocks₁₁ with hA₀
  set B₀ := γ.toBlocks₁₂ with hB₀
  set C₀ := γ.toBlocks₂₁ with hC₀
  set D₀ := γ.toBlocks₂₂ with w341762
  set A := A₀.map (Int.cast : ℤ → ℂ) with hA
  set B := B₀.map (Int.cast : ℤ → ℂ) with hB
  set C := C₀.map (Int.cast : ℤ → ℂ) with hC
  set D := D₀.map (Int.cast : ℤ → ℂ) with hD
  have hAC : Aᵀ * C = Cᵀ * A := by
    simpa [A, C, w137344, transpose_map] using w578583 w357371
  have hBD : Bᵀ * D = Dᵀ * B := by
    simpa [B, D, w137344, transpose_map] using w578583 w760544
  have hAD : Aᵀ * D - Cᵀ * B = 1 := by
    simpa [A, B, C, D, w137344, transpose_map, Matrix.map_sub] using w578583 w724255
  have hCD : C * Dᵀ = D * Cᵀ := by
    simpa [C, D, w137344, transpose_map] using w578583 w162627
  have hDA : Dᵀ * A - Bᵀ * C = 1 := by
    simpa [transpose_sub, transpose_mul] using congrArg transpose hAD
  have w925897 : τᵀ = τ := hτ.1
  set Q := w072645 γ τ with hQ
  have w880091 : Q = C * τ + D := rfl
  have w869645 : Qᵀ = τ * Cᵀ + Dᵀ := by rw [w880091, transpose_add, transpose_mul, w925897]
  have w790002 : (w067932 γ τ)ᵀ = τ * Aᵀ + Bᵀ := by
    rw [show w067932 γ τ = A * τ + B from rfl, transpose_add, transpose_mul, w925897]
  have w557112 : IsUnit Q.det := isUnit_iff_ne_zero.mpr (w739176 hγ hτ)
  have w360298 : Q⁻¹ * Q = 1 := nonsing_inv_mul Q w557112
  have w502841 : Q * Q⁻¹ = 1 := mul_nonsing_inv Q w557112
  set M := (Q⁻¹)ᵀ with hM
  have w083861 : M * Qᵀ = 1 := by rw [hM, ← transpose_mul, w502841, transpose_one]
  have w187120 : Qᵀ * M = 1 := by rw [hM, ← transpose_mul, w360298, transpose_one]
  set S := Q⁻¹ * C with hS
  have w103354 : C * Qᵀ = Q * Cᵀ := by
    rw [w869645, w880091, Matrix.mul_add, Matrix.add_mul, hCD, Matrix.mul_assoc]
  have w961691 : Sᵀ = S := by
    rw [hS, transpose_mul]
    calc Cᵀ * (Q⁻¹)ᵀ = Q⁻¹ * (Q * Cᵀ) * (Q⁻¹)ᵀ := by
          rw [← Matrix.mul_assoc Q⁻¹ Q, w360298, Matrix.one_mul]
      _ = Q⁻¹ * (C * (Qᵀ * (Q⁻¹)ᵀ)) := by rw [← w103354]; simp only [Matrix.mul_assoc]
      _ = Q⁻¹ * C := by rw [← hM, w187120, Matrix.mul_one]
  have hsym : Qᵀ * w067932 γ τ = (w067932 γ τ)ᵀ * Q := by
    have h := w766035 hAC hBD hAD τ τ
    rw [sub_self, ← w869645, ← w790002, sub_eq_zero] at h
    exact h
  have w595374 : Qᵀ * w078386 γ τ = (w067932 γ τ)ᵀ := by
    rw [show w078386 γ τ = w067932 γ τ * Q⁻¹ from rfl, ← Matrix.mul_assoc,
      hsym, Matrix.mul_assoc, w502841, Matrix.mul_one]
  have hI₁ : Qᵀ * A - (w067932 γ τ)ᵀ * C = 1 := by
    have e : (τ * Cᵀ + Dᵀ) * A - (τ * Aᵀ + Bᵀ) * C - 1 =
        τ * (Cᵀ * A - Aᵀ * C) + (Dᵀ * A - Bᵀ * C - 1) := by noncomm_ring
    rw [hAC, hDA, sub_self, sub_self, Matrix.mul_zero, zero_add, ← w869645, ← w790002] at e
    exact sub_eq_zero.mp e
  have hI₂ : (w067932 γ τ)ᵀ * D - Qᵀ * B = τ := by
    have e : (τ * Aᵀ + Bᵀ) * D - (τ * Cᵀ + Dᵀ) * B - τ =
        τ * (Aᵀ * D - Cᵀ * B - 1) + (Bᵀ * D - Dᵀ * B) := by noncomm_ring
    rw [hAD, hBD, sub_self, sub_self, Matrix.mul_zero, add_zero, ← w869645, ← w790002] at e
    exact sub_eq_zero.mp e
  have w119982 : ∀ m₁ m₂ : Fin g → ℤ, M *ᵥ (w905737 m₁ + τ *ᵥ w905737 m₂) =
      w905737 (A₀ *ᵥ m₁ - B₀ *ᵥ m₂) +
        w078386 γ τ *ᵥ w905737 (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂) := by
    intro m₁ m₂
    have key : Qᵀ *ᵥ (w905737 (A₀ *ᵥ m₁ - B₀ *ᵥ m₂) +
        w078386 γ τ *ᵥ w905737 (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂)) =
        w905737 m₁ + τ *ᵥ w905737 m₂ := by
      rw [mulVec_add, mulVec_mulVec, w595374, w050937, w874886, w178458,
        w454016, w454016, w454016, w454016]
      calc _ = ((Qᵀ * A) *ᵥ w905737 m₁ - ((w067932 γ τ)ᵀ * C) *ᵥ w905737 m₁) +
            (((w067932 γ τ)ᵀ * D) *ᵥ w905737 m₂ - (Qᵀ * B) *ᵥ w905737 m₂) := by
            simp only [mulVec_add, mulVec_sub, mulVec_neg, mulVec_mulVec]
            abel
        _ = w905737 m₁ + τ *ᵥ w905737 m₂ := by
            rw [← sub_mulVec, ← sub_mulVec, hI₁, hI₂, one_mulVec]
    rw [← key, mulVec_mulVec, w083861, one_mulVec]
  have hsurj : ∀ n₁ n₂ : Fin g → ℤ, ∃ m₁ m₂ : Fin g → ℤ,
      A₀ *ᵥ m₁ - B₀ *ᵥ m₂ = n₁ ∧ -(C₀ *ᵥ m₁) + D₀ *ᵥ m₂ = n₂ := by
    intro n₁ n₂
    have w840625 : D₀ * A₀ᵀ - C₀ * B₀ᵀ = 1 := by
      simpa [transpose_sub, transpose_mul] using congrArg transpose w908440
    refine ⟨D₀ᵀ *ᵥ n₁ + B₀ᵀ *ᵥ n₂, C₀ᵀ *ᵥ n₁ + A₀ᵀ *ᵥ n₂, ?_, ?_⟩
    · calc _ = (A₀ * D₀ᵀ - B₀ * C₀ᵀ) *ᵥ n₁ + (A₀ * B₀ᵀ - B₀ * A₀ᵀ) *ᵥ n₂ := by
            simp only [mulVec_add, sub_mulVec, mulVec_mulVec]
            abel
        _ = n₁ := by rw [w908440, hAB₀, sub_self, zero_mulVec, one_mulVec, add_zero]
    · calc _ = (D₀ * C₀ᵀ - C₀ * D₀ᵀ) *ᵥ n₁ + (D₀ * A₀ᵀ - C₀ * B₀ᵀ) *ᵥ n₂ := by
            simp only [mulVec_add, sub_mulVec, mulVec_mulVec]
            abel
        _ = n₂ := by rw [w162627, sub_self, zero_mulVec, w840625, one_mulVec, zero_add]
  set d₁ : Fin g → ℤ := fun i => (A₀ᵀ * C₀) i i with hd₁
  set d₂ : Fin g → ℤ := fun i => (B₀ᵀ * D₀) i i with hd₂
  set e : Fin g → ℂ := (1 / 2 : ℂ) • (τ *ᵥ w905737 d₁ + w905737 d₂) with he
  set q := w465962 S e (w905737 d₁) with hq
  have w354342 : ∀ (a : ℕ) (m₁ m₂ : Fin g → ℤ) (z : Fin g → ℂ),
      exp (a * q (z + (w905737 m₁ + τ *ᵥ w905737 m₂))) *
          exp (w130967 a (w078386 γ τ)
            (w905737 (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂)) (M *ᵥ z + M *ᵥ e)) =
        exp (w130967 a τ (w905737 m₂) z) * exp (a * q z) := by
    intro a m₁ m₂ z
    have w144644 : C *ᵥ (w905737 m₁ + τ *ᵥ w905737 m₂) =
        Q *ᵥ w905737 m₂ - w905737 (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂) := by
      rw [w874886, w178458, w454016, w454016, w880091]
      simp only [mulVec_add, add_mulVec, ← mulVec_mulVec]
      abel
    have w285604 : S *ᵥ (w905737 m₁ + τ *ᵥ w905737 m₂) =
        w905737 m₂ - Q⁻¹ *ᵥ w905737 (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂) := by
      rw [hS, ← mulVec_mulVec, w144644, mulVec_sub, mulVec_mulVec, w360298, one_mulVec]
    have w759487 := w493351 a z w925897 w961691 w285604 (w119982 m₁ m₂) he
    obtain ⟨k, hk⟩ := w496132 w357371 w760544 w724255 m₁ m₂
    have w860707 : w905737 d₁ ⬝ᵥ w905737 m₁ - w905737 d₂ ⬝ᵥ w905737 m₂ -
        w905737 m₁ ⬝ᵥ w905737 m₂ + w905737 (A₀ *ᵥ m₁ - B₀ *ᵥ m₂) ⬝ᵥ
          w905737 (-(C₀ *ᵥ m₁) + D₀ *ᵥ m₂) = 2 * (k : ℂ) := by
      simp only [w324327]
      exact_mod_cast hk
    rw [w860707, mulVec_add] at w759487
    rw [← Complex.exp_add, ← Complex.exp_add, w759487, Complex.exp_add _ (Real.pi * I * a * _),
      show (Real.pi * I * a * (2 * (k : ℂ)) : ℂ) = ((a * k : ℤ) : ℂ) * (2 * Real.pi * I) by
        push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hinv : ∀ w, ∃ z, M *ᵥ z + M *ᵥ e = w := fun w =>
    ⟨Qᵀ *ᵥ w - e, by rw [mulVec_sub, sub_add_cancel, mulVec_mulVec, w083861, one_mulVec]⟩
  have w146431 : Differentiable ℂ q := by
    rw [hq]
    unfold w465962
    simp only [dotProduct, mulVec]
    fun_prop
  have w745081 : ∀ X : Matrix (Fin g) (Fin g) ℂ, Differentiable ℂ (fun z : Fin g → ℂ => X *ᵥ z) :=
    fun X => (LinearMap.toContinuousLinearMap (Matrix.mulVecLin X)).differentiable
  refine ⟨M, M *ᵥ e, q, ?_, fun a _ f => ?_⟩
  · rw [hM, det_transpose]
    exact isUnit_nonsing_inv_det Q w557112
  rw [w540372, w540372,
    w426834 A₀ B₀ C₀ D₀ w119982 (w354342 a) hsurj hinv f]
  refine and_congr_left' ⟨fun hf => ?_, fun hF => ?_⟩
  · exact ((w146431.const_mul (a : ℂ)).cexp).mul (hf.comp ((w745081 M).add_const _))
  · have hf : f = fun w => exp (-(a * q (Qᵀ *ᵥ w - e))) *
        (exp (a * q (Qᵀ *ᵥ w - e)) * f (M *ᵥ (Qᵀ *ᵥ w - e) + M *ᵥ e)) := by
      funext w
      rw [mulVec_sub, sub_add_cancel, mulVec_mulVec, w083861, one_mulVec, ← mul_assoc,
        ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    rw [hf]
    have hz : Differentiable ℂ (fun w : Fin g → ℂ => Qᵀ *ᵥ w - e) := (w745081 _).sub_const _
    exact ((w146431.comp hz).const_mul (a : ℂ)).neg.cexp.mul (hF.comp hz)

end w439130.w611278
