module
public import P.M04194
public import P.M91193
public import P.M13684

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

private lemma w614308 {t x y u v w : ℂ} (h : x + y + w = u + v) :
    exp x * (exp y * t) * exp w = exp u * (t * exp v) := by
  calc exp x * (exp y * t) * exp w = t * exp (x + y + w) := by
        rw [Complex.exp_add, Complex.exp_add]; ring
    _ = exp u * (t * exp v) := by rw [h, Complex.exp_add]; ring

abbrev w936346 (A : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  A.map (Int.cast : ℤ → ℂ)

private lemma w454016 (A : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    w905737 (A *ᵥ n) = w936346 A *ᵥ w905737 n := by
  ext j
  simp [w905737, mulVec, dotProduct]

private lemma w178458 (n : Fin g → ℤ) : w905737 (-n) = -w905737 n := by
  ext j
  simp [w905737]

private lemma w193458 (M : Matrix (Fin g) (Fin g) ℂ) (v w : Fin g → ℂ) :
    (M *ᵥ v) ⬝ᵥ w = v ⬝ᵥ Mᵀ *ᵥ w := by
  rw [dotProduct_mulVec, vecMul_transpose]

private theorem w038261 {τ' P : Matrix (Fin g) (Fin g) ℂ}
    {A C : Matrix (Fin g) (Fin g) ℤ} (hτ' : τ'.IsSymm)
    (hP : P = w936346 A - τ' * w936346 C) (hN : ((w936346 C)ᵀ * P).IsSymm)
    (a b α : Fin g → ℂ)
    (ha : ∀ n : Fin g → ℤ, exp (2 * Real.pi * I * (a ⬝ᵥ w905737 (A *ᵥ n)) +
        2 * Real.pi * I * (b ⬝ᵥ w905737 (C *ᵥ n)) -
        Real.pi * I * (w905737 n ⬝ᵥ ((w936346 C)ᵀ * w936346 A) *ᵥ w905737 n)) =
      exp (2 * Real.pi * I * (α ⬝ᵥ w905737 n)))
    (n : Fin g → ℤ) (z : Fin g → ℂ) :
    w365219 τ' a b (P *ᵥ (z + w905737 n)) *
        exp (-(Real.pi * I * ((z + w905737 n) ⬝ᵥ ((w936346 C)ᵀ * P) *ᵥ (z + w905737 n)))) =
      exp (2 * Real.pi * I * (α ⬝ᵥ w905737 n)) *
        (w365219 τ' a b (P *ᵥ z) *
          exp (-(Real.pi * I * (z ⬝ᵥ ((w936346 C)ᵀ * P) *ᵥ z)))) := by
  set N := (w936346 C)ᵀ * P with w902749
  set w733006 := w905737 n
  have hsplit : P *ᵥ (z + w733006) = P *ᵥ z + τ' *ᵥ w905737 (-(C *ᵥ n)) + w905737 (A *ᵥ n) := by
    rw [w178458, w454016, w454016, hP]
    simp only [mulVec_add, sub_mulVec, mulVec_neg, ← mulVec_mulVec]
    abel
  rw [hsplit, w358535, w522241 hτ', ← ha n]
  have f1 : w905737 (-(C *ᵥ n)) ⬝ᵥ τ' *ᵥ w905737 (-(C *ᵥ n)) =
      w733006 ⬝ᵥ ((w936346 C)ᵀ * w936346 A) *ᵥ w733006 - w733006 ⬝ᵥ N *ᵥ w733006 := by
    rw [w178458, w454016, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
      w193458, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc,
      show τ' * w936346 C = w936346 A - P by rw [hP]; abel, Matrix.mul_sub, sub_mulVec,
      dotProduct_sub]
  have f2 : w905737 (-(C *ᵥ n)) ⬝ᵥ (P *ᵥ z + b) = -(w733006 ⬝ᵥ N *ᵥ z) -
      b ⬝ᵥ w905737 (C *ᵥ n) := by
    rw [w178458, neg_dotProduct, dotProduct_add, w902749, ← mulVec_mulVec,
      ← w193458, dotProduct_comm (w905737 (C *ᵥ n)) b, w454016]
    ring
  have w816711 : (z + w733006) ⬝ᵥ N *ᵥ (z + w733006) = z ⬝ᵥ N *ᵥ z + 2 * (w733006 ⬝ᵥ N *ᵥ z) + w733006 ⬝ᵥ N *ᵥ w733006 := by
    have := w121944 hN z w733006
    simp only [mulVec_add, dotProduct_add, add_dotProduct]
    rw [this]
    ring
  refine w614308 ?_
  rw [f1, f2, w816711]
  ring

private theorem w925929 {τ τ' P : Matrix (Fin g) (Fin g) ℂ}
    {B C D : Matrix (Fin g) (Fin g) ℤ} (hτ : τ.IsSymm) (hτ' : τ'.IsSymm)
    (hP : P * τ = τ' * w936346 D - w936346 B)
    (hQ : ((w936346 D)ᵀ + τ * (w936346 C)ᵀ) * P = 1)
    (hN : ((w936346 C)ᵀ * P).IsSymm) (a b β : Fin g → ℂ)
    (hb : ∀ m : Fin g → ℤ, exp (2 * Real.pi * I * (a ⬝ᵥ w905737 (-(B *ᵥ m))) -
        2 * Real.pi * I * (b ⬝ᵥ w905737 (D *ᵥ m)) -
        Real.pi * I * (w905737 m ⬝ᵥ ((w936346 D)ᵀ * w936346 B) *ᵥ w905737 m)) =
      exp (-(2 * Real.pi * I * (β ⬝ᵥ w905737 m))))
    (m : Fin g → ℤ) (z : Fin g → ℂ) :
    w365219 τ' a b (P *ᵥ (z + τ *ᵥ w905737 m)) *
        exp (-(Real.pi * I * ((z + τ *ᵥ w905737 m) ⬝ᵥ ((w936346 C)ᵀ * P) *ᵥ
          (z + τ *ᵥ w905737 m)))) =
      exp (-(Real.pi * I * (w905737 m ⬝ᵥ τ *ᵥ w905737 m)) -
          2 * Real.pi * I * (w905737 m ⬝ᵥ (z + β))) *
        (w365219 τ' a b (P *ᵥ z) *
          exp (-(Real.pi * I * (z ⬝ᵥ ((w936346 C)ᵀ * P) *ᵥ z)))) := by
  set N := (w936346 C)ᵀ * P with w902749
  set mv := w905737 m
  have hsplit : P *ᵥ (z + τ *ᵥ mv) =
      P *ᵥ z + τ' *ᵥ w905737 (D *ᵥ m) + w905737 (-(B *ᵥ m)) := by
    rw [w178458, w454016, w454016, mulVec_add, mulVec_mulVec, hP,
      sub_mulVec, ← mulVec_mulVec]
    abel
  rw [hsplit, w358535, w522241 hτ']
  have hb' := hb m
  have hQ' : (w936346 D)ᵀ * P + τ * (N) = 1 := by
    rw [w902749, ← Matrix.mul_assoc, ← Matrix.add_mul]; exact hQ
  have w909425 : w905737 (D *ᵥ m) ⬝ᵥ τ' *ᵥ w905737 (D *ᵥ m) +
      (τ *ᵥ mv) ⬝ᵥ N *ᵥ (τ *ᵥ mv) = mv ⬝ᵥ τ *ᵥ mv + mv ⬝ᵥ ((w936346 D)ᵀ * w936346 B) *ᵥ mv := by
    rw [w454016, w193458, w193458, mulVec_mulVec, mulVec_mulVec,
      mulVec_mulVec, mulVec_mulVec, hτ.eq, ← dotProduct_add, ← add_mulVec]
    have : (w936346 D)ᵀ * τ' * w936346 D + τ * N * τ =
        τ + (w936346 D)ᵀ * w936346 B := by
      rw [Matrix.mul_assoc _ τ', show τ' * w936346 D = P * τ + w936346 B by
        rw [hP]; abel, Matrix.mul_add, ← Matrix.mul_assoc, add_right_comm, ← Matrix.add_mul, hQ',
        Matrix.one_mul]
    rw [this, add_mulVec, dotProduct_add]
  have g2 : w905737 (D *ᵥ m) ⬝ᵥ P *ᵥ z + (τ *ᵥ mv) ⬝ᵥ N *ᵥ z = mv ⬝ᵥ z := by
    rw [w454016, w193458, w193458, mulVec_mulVec, mulVec_mulVec,
      hτ.eq, ← dotProduct_add, ← add_mulVec, hQ', one_mulVec]
  have w816711 : (z + τ *ᵥ mv) ⬝ᵥ N *ᵥ (z + τ *ᵥ mv) =
      z ⬝ᵥ N *ᵥ z + 2 * ((τ *ᵥ mv) ⬝ᵥ N *ᵥ z) + (τ *ᵥ mv) ⬝ᵥ N *ᵥ (τ *ᵥ mv) := by
    have := w121944 hN z (τ *ᵥ mv)
    simp only [mulVec_add, dotProduct_add, add_dotProduct]
    rw [this]
    ring
  have hu : exp (-(Real.pi * I * (mv ⬝ᵥ τ *ᵥ mv)) - 2 * Real.pi * I * (mv ⬝ᵥ (z + β))) =
      exp (-(Real.pi * I * (mv ⬝ᵥ τ *ᵥ mv)) - 2 * Real.pi * I * (mv ⬝ᵥ z) +
        (2 * Real.pi * I * (a ⬝ᵥ w905737 (-(B *ᵥ m))) -
          2 * Real.pi * I * (b ⬝ᵥ w905737 (D *ᵥ m)) -
          Real.pi * I * (mv ⬝ᵥ ((w936346 D)ᵀ * w936346 B) *ᵥ mv))) := by
    rw [Complex.exp_add _ (_ - _), hb', ← Complex.exp_add]
    congr 1
    rw [dotProduct_add, dotProduct_comm mv β]
    ring
  rw [hu]
  refine w614308 ?_
  rw [w816711, dotProduct_add, dotProduct_comm (w905737 (D *ᵥ m)) b]
  linear_combination (-(↑Real.pi * I)) * w909425 - 2 * ↑Real.pi * I * g2

private lemma w407887 {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (h : fromBlocks A B C D ∈ symplecticGroup (Fin g) ℤ) :
    (w936346 A)ᵀ * w936346 C = (w936346 C)ᵀ * w936346 A ∧
      (w936346 B)ᵀ * w936346 D = (w936346 D)ᵀ * w936346 B ∧
      (w936346 A)ᵀ * w936346 D - (w936346 C)ᵀ * w936346 B = 1 ∧
      w936346 C * (w936346 D)ᵀ = w936346 D * (w936346 C)ᵀ ∧
      (w936346 D)ᵀ * w936346 A - (w936346 B)ᵀ * w936346 C = 1 := by
  obtain ⟨h₁, h₂, h₃, -, h₅, -⟩ := w409022 h
  have h₆ := w142751 h
  have hc : ∀ X Y : Matrix (Fin g) (Fin g) ℤ, X = Y → w936346 X = w936346 Y :=
    fun X Y hXY => by rw [hXY]
  have hmul : ∀ X Y : Matrix (Fin g) (Fin g) ℤ,
      w936346 (X * Y) = w936346 X * w936346 Y :=
    fun X Y => (Int.castRingHom ℂ).mapMatrix.map_mul X Y
  have hsub : ∀ X Y : Matrix (Fin g) (Fin g) ℤ,
      w936346 (X - Y) = w936346 X - w936346 Y :=
    fun X Y => (Int.castRingHom ℂ).mapMatrix.map_sub X Y
  have w313712 : w936346 (1 : Matrix (Fin g) (Fin g) ℤ) = 1 :=
    (Int.castRingHom ℂ).mapMatrix.map_one
  have w592256 : ∀ X : Matrix (Fin g) (Fin g) ℤ, w936346 Xᵀ = (w936346 X)ᵀ :=
    fun X => Matrix.transpose_map
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := hc _ _ h₁; rwa [hmul, hmul, w592256, w592256] at this
  · have := hc _ _ h₂; rwa [hmul, hmul, w592256, w592256] at this
  · have := hc _ _ h₃; rwa [hsub, hmul, hmul, w592256, w592256, w313712] at this
  · have := hc _ _ h₅; rwa [hmul, hmul, w592256, w592256] at this
  · have := hc _ _ h₆; rwa [hsub, hmul, hmul, w592256, w592256, w313712] at this

theorem w359579 (hact : w826121)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) :
    w137641 (w078386 γ τ) ∧ IsUnit ((w072645 γ τ)⁻¹ᵀ).det ∧
      (w072645 γ τ)⁻¹ᵀ =
        w936346 γ.toBlocks₁₁ - w078386 γ τ * w936346 γ.toBlocks₂₁ ∧
      (w072645 γ τ)⁻¹ᵀ * τ =
        w078386 γ τ * w936346 γ.toBlocks₂₂ - w936346 γ.toBlocks₁₂ ∧
      ((w936346 γ.toBlocks₂₂)ᵀ + τ * (w936346 γ.toBlocks₂₁)ᵀ) *
        (w072645 γ τ)⁻¹ᵀ = 1 ∧
      ((w936346 γ.toBlocks₂₁)ᵀ * (w072645 γ τ)⁻¹ᵀ).IsSymm := by
  obtain ⟨w557112, w297726, -⟩ := hact g γ hγ τ hτ
  obtain ⟨hCA, hBD, hAD, hCD, hDA⟩ :=
    w407887 (w629501 hγ)
  set w751243 := w936346 γ.toBlocks₁₁
  set w708367 := w936346 γ.toBlocks₁₂
  set w189078 := w936346 γ.toBlocks₂₁
  set Dc := w936346 γ.toBlocks₂₂
  set Q := w072645 γ τ with w880091
  set τ' := w078386 γ τ with w119154
  have w038899 : Q * Q⁻¹ = 1 := mul_nonsing_inv Q w557112
  have hQQ' : Q⁻¹ * Q = 1 := nonsing_inv_mul Q w557112
  have hPQ : Q⁻¹ᵀ * Qᵀ = 1 := by rw [← transpose_mul, w038899, transpose_one]
  have hQP : Qᵀ * Q⁻¹ᵀ = 1 := by rw [← transpose_mul, hQQ', transpose_one]
  have w717004 : Qᵀ = Dcᵀ + τ * w189078ᵀ := by
    rw [w880091, w072645, transpose_add, transpose_mul, hτ.1.eq, add_comm]
  have huniq : ∀ X Y : Matrix (Fin g) (Fin g) ℂ, Qᵀ * X = Y → X = Q⁻¹ᵀ * Y := by
    intro X Y hXY
    rw [← hXY, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  have w006630 : Qᵀ * τ' = τ * w751243ᵀ + w708367ᵀ := by
    conv_lhs => rw [← w297726.1.eq]
    rw [w119154, w078386, transpose_mul, ← Matrix.mul_assoc, hQP, Matrix.one_mul,
      w067932, transpose_add, transpose_mul, hτ.1.eq]
  refine ⟨w297726, ?_, ?_, ?_, ?_, ?_⟩
  · rw [det_transpose]
    exact (isUnit_nonsing_inv_det Q w557112)
  · symm
    rw [← Matrix.mul_one (Q⁻¹ᵀ)]
    apply huniq
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, w006630, w717004]
    simp only [Matrix.add_mul, Matrix.mul_assoc]
    rw [hCA, ← hDA]
    abel
  · symm
    apply huniq
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, w006630, w717004]
    simp only [Matrix.add_mul, Matrix.mul_assoc]
    rw [hBD, sub_eq_iff_eq_add.mp hAD, Matrix.mul_add, Matrix.mul_one]
    abel
  · rw [← w717004, hQP]
  · have hC : Q * w189078ᵀ = w189078 * Qᵀ := by
      rw [w717004, w880091, w072645, Matrix.add_mul, Matrix.mul_add, hCD,
        Matrix.mul_assoc]
      abel
    have hsym : w189078ᵀ * Q⁻¹ᵀ = Q⁻¹ * w189078 := by
      calc w189078ᵀ * Q⁻¹ᵀ = Q⁻¹ * (Q * w189078ᵀ) * Q⁻¹ᵀ := by
            rw [← Matrix.mul_assoc, hQQ', Matrix.one_mul]
        _ = Q⁻¹ * w189078 := by rw [hC, Matrix.mul_assoc, Matrix.mul_assoc, hQP, Matrix.mul_one]
    unfold Matrix.IsSymm
    rw [transpose_mul, transpose_transpose, transpose_transpose, hsym]

private lemma w795961 (u v : Fin g → ℤ) :
    (fun i => (u i : ℂ) / 2) ⬝ᵥ w905737 v = ((u ⬝ᵥ v : ℤ) : ℂ) / 2 := by
  simp only [dotProduct, w905737, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma w245167 (S : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    w905737 n ⬝ᵥ w936346 S *ᵥ w905737 n = ((n ⬝ᵥ S *ᵥ n : ℤ) : ℂ) := by
  rw [← w454016]
  simp [dotProduct, w905737]

private lemma w262895 (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (w936346 X)ᵀ * w936346 Y = w936346 (Xᵀ * Y) := by
  rw [show w936346 (Xᵀ * Y) = w936346 Xᵀ * w936346 Y from
    (Int.castRingHom ℂ).mapMatrix.map_mul _ _]
  rfl

private lemma w452141 (j : ℤ) : exp (Real.pi * I * (2 * j)) = 1 := by
  rw [Complex.exp_eq_one_iff]
  exact ⟨j, by ring⟩

private lemma w163554 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (n : Fin g → ℤ) :
    exp (2 * Real.pi * I * ((fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ w905737 (γ.toBlocks₁₁ *ᵥ n)) +
        2 * Real.pi * I * ((fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ w905737 (γ.toBlocks₂₁ *ᵥ n)) -
        Real.pi * I * (w905737 n ⬝ᵥ ((w936346 γ.toBlocks₂₁)ᵀ *
          w936346 γ.toBlocks₁₁) *ᵥ w905737 n)) =
      exp (2 * Real.pi * I * ((0 : Fin g → ℂ) ⬝ᵥ w905737 n)) := by
  have hb := w629501 hγ
  obtain ⟨hCA, -, -, -, -, -⟩ := w409022 hb
  obtain ⟨k, hk⟩ := w760691 hb
  have hS : (γ.toBlocks₁₁ᵀ * γ.toBlocks₂₁).IsSymm := by
    unfold Matrix.IsSymm; rw [transpose_mul, transpose_transpose, hCA]
  obtain ⟨k', hk'⟩ := w249637 hS n
  obtain ⟨j, hint⟩ : ∃ j : ℤ, (fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i) ⬝ᵥ (γ.toBlocks₁₁ *ᵥ n) +
      (fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i) ⬝ᵥ (γ.toBlocks₂₁ *ᵥ n) -
      n ⬝ᵥ (γ.toBlocks₂₁ᵀ * γ.toBlocks₁₁) *ᵥ n = 2 * j := by
    refine ⟨k ⬝ᵥ n - k', ?_⟩
    rw [← hCA, hk', dotProduct_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      ← mulVec_transpose, ← add_dotProduct, hk, add_dotProduct, smul_dotProduct]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [zero_dotProduct, mul_zero, Complex.exp_zero, w795961,
    w795961, w262895,
    w245167]
  have hc := congrArg (fun x : ℤ => (x : ℂ)) hint
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hc
  rw [← w452141 j]
  congr 1
  linear_combination (↑Real.pi * I) * hc

private lemma w396727 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (m : Fin g → ℤ) :
    exp (2 * Real.pi * I * ((fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ
          w905737 (-(γ.toBlocks₁₂ *ᵥ m))) -
        2 * Real.pi * I * ((fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2) ⬝ᵥ
          w905737 (γ.toBlocks₂₂ *ᵥ m)) -
        Real.pi * I * (w905737 m ⬝ᵥ ((w936346 γ.toBlocks₂₂)ᵀ *
          w936346 γ.toBlocks₁₂) *ᵥ w905737 m)) =
      exp (-(2 * Real.pi * I * ((0 : Fin g → ℂ) ⬝ᵥ w905737 m))) := by
  have hb := w629501 hγ
  obtain ⟨-, hBD, -, -, -, -⟩ := w409022 hb
  obtain ⟨k, hk⟩ := w383001 hb
  have hS : (γ.toBlocks₁₂ᵀ * γ.toBlocks₂₂).IsSymm := by
    unfold Matrix.IsSymm; rw [transpose_mul, transpose_transpose, hBD]
  obtain ⟨k', hk'⟩ := w249637 hS m
  obtain ⟨j, hint⟩ : ∃ j : ℤ, (fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i) ⬝ᵥ
      (-(γ.toBlocks₁₂ *ᵥ m)) - (fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i) ⬝ᵥ
      (γ.toBlocks₂₂ *ᵥ m) - m ⬝ᵥ (γ.toBlocks₂₂ᵀ * γ.toBlocks₁₂) *ᵥ m = 2 * j := by
    refine ⟨-(k ⬝ᵥ m + k'), ?_⟩
    have w053627 := congrArg (· ⬝ᵥ m) hk
    simp only [add_dotProduct, smul_dotProduct] at w053627
    rw [← hBD, hk', dotProduct_neg, dotProduct_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      ← mulVec_transpose]
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at w053627
    linear_combination (-1 : ℤ) * w053627
  rw [zero_dotProduct, mul_zero, neg_zero, Complex.exp_zero, w795961,
    w795961, w262895,
    w245167]
  have hc := congrArg (fun x : ℤ => (x : ℂ)) hint
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hc
  rw [← w452141 j]
  congr 1
  linear_combination (↑Real.pi * I) * hc

theorem w312606 (hact : w826121) (w477261 : w757716)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) :
    ∃ s : ℂ, ∀ z : Fin g → ℂ,
      w365219 (w078386 γ τ)
          (fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2)
          (fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2)
          ((w072645 γ τ)⁻¹ᵀ *ᵥ z) *
        exp (-(Real.pi * I * (z ⬝ᵥ ((w936346 γ.toBlocks₂₁)ᵀ *
          (w072645 γ τ)⁻¹ᵀ) *ᵥ z))) =
      s * w365219 τ 0 0 z := by
  obtain ⟨w297726, -, hP₁, hP₂, hQ, hN⟩ := w359579 hact hγ hτ
  refine w159796 w477261 hτ 0 0 ?_
    (fun n z => w038261 w297726.1 hP₁ hN _ _ 0
      (w163554 hγ) n z)
    (fun m z => w925929 hτ.1 w297726.1 hP₂ hQ hN _ _ 0
      (w396727 hγ) m z)
  have h2 : ∀ u : Fin g → ℤ, (fun i => ((u i : ℤ) : ℂ) / 2) = fun i => ((u i : ℤ) : ℂ) / ((2 : ℕ) : ℂ) :=
    fun u => by simp
  rw [h2, h2]
  have hq : Differentiable ℂ fun z : Fin g → ℂ => z ⬝ᵥ ((w936346 γ.toBlocks₂₁)ᵀ *
      (w072645 γ τ)⁻¹ᵀ) *ᵥ z := by
    unfold dotProduct mulVec dotProduct; fun_prop
  exact (w727874 2 two_pos w297726 _ _ _).mul
    ((hq.const_mul _).neg.cexp)

theorem w602105 (hact : w826121)
    (w477261 : w757716) (hnz : w277865)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) :
    ∃ s : ℂ, s ≠ 0 ∧ ∀ z : Fin g → ℂ,
      w365219 (w078386 γ τ)
          (fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2)
          (fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2)
          ((w072645 γ τ)⁻¹ᵀ *ᵥ z) *
        exp (-(Real.pi * I * (z ⬝ᵥ ((w936346 γ.toBlocks₂₁)ᵀ *
          (w072645 γ τ)⁻¹ᵀ) *ᵥ z))) =
      s * w365219 τ 0 0 z := by
  obtain ⟨s, hs⟩ := w312606 hact w477261 hγ hτ
  refine ⟨s, fun h0 => ?_, hs⟩
  obtain ⟨w297726, w577635, -⟩ := w359579 hact hγ hτ
  set P := (w072645 γ τ)⁻¹ᵀ
  obtain ⟨z₀, hz₀⟩ := hnz g 2 _ w297726
    (w915798 2 two_pos fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i,
      w915798 2 two_pos fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i)
  have hPz : P *ᵥ (P⁻¹ *ᵥ z₀) = z₀ := by
    rw [mulVec_mulVec, mul_nonsing_inv P ((P.isUnit_iff_isUnit_det).1
      ((P.isUnit_iff_isUnit_det).2 w577635)), one_mulVec]
  have h := hs (P⁻¹ *ᵥ z₀)
  rw [h0, zero_mul, hPz] at h
  have h2 : ∀ u : Fin g → ℤ, (fun i => ((u i : ℤ) : ℂ) / 2) = fun i => ((u i : ℤ) : ℂ) / ((2 : ℕ) : ℂ) :=
    fun u => by simp
  rw [h2, h2, w182540 2 two_pos] at h
  simp only [mul_eq_zero, Complex.exp_ne_zero, false_or, or_false] at h
  exact hz₀ h

end w439130.w611278
