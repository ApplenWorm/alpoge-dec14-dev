module
public import P.M20477
public import P.M91956
public import P.M27063
public import P.M51412

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

private theorem w987514 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    {B : Matrix (Fin g) (Fin g) ℤ} (hB : B.IsSymm) : w137641 (τ + B.map (Int.cast : ℤ → ℂ)) := by
  refine ⟨hτ.1.add (hB.map _), ?_⟩
  have h : (τ + B.map (Int.cast : ℤ → ℂ)).map Complex.im = τ.map Complex.im := by
    ext i j
    simp
  rw [h]
  exact hτ.2

private theorem w657906 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) :
    IsUnit τ.det ∧ w137641 (-τ⁻¹) := by
  obtain ⟨h1, h2, -⟩ :=
    w998996 g (J (Fin g) ℤ) (SymplecticGroup.J_mem _ _) τ hτ
  have hd : w072645 (J (Fin g) ℤ) τ = τ := by
    simp [w072645, J]
  have hm : (-1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = -1 := by
    ext i j
    by_cases h : i = j <;> simp [one_apply, h]
  have ha : w078386 (J (Fin g) ℤ) τ = -τ⁻¹ := by
    rw [w078386, hd]
    simp [w067932, J, hm]
  rw [hd] at h1
  rw [ha] at h2
  exact ⟨h1, h2⟩

private theorem w982323 {A : Matrix (Fin g) (Fin g) ℂ} (h : IsUnit A.det) :
    (-A)⁻¹ = -A⁻¹ :=
  inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _ h])

private theorem w090741 (τ : Matrix (Fin g) (Fin g) ℂ) :
    w912210 τ 0 0 = w365219 τ 0 0 0 := by
  unfold w912210 w365219
  congr 1
  ext n
  have h0 : (fun j => (((0 : Fin g → ℝ) j : ℝ) : ℂ)) = 0 := by
    funext j
    simp
  have w573381 : (fun j => (n j : ℂ) + (((0 : Fin g → ℝ) j : ℝ) : ℂ)) = w905737 n + 0 := by
    funext j
    simp [w905737]
  rw [h0, w573381]
  simp

private theorem w271422 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    {B : Matrix (Fin g) (Fin g) ℤ} (hB : B.IsSymm)
    (w557112 : IsUnit ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1).det) :
    ∃ κ : ℂ, κ ^ 2 = ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1).det ∧
      w912210 (τ * ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹) 0 0 = κ * w912210 τ 0 0 := by
  set C : Matrix (Fin g) (Fin g) ℤ := 2 • B with w517777
  have hC : C.IsSymm := hB.smul 2
  obtain ⟨hshift, -, -⟩ := w880629 g
  set w189078 : Matrix (Fin g) (Fin g) ℂ := C.map (Int.cast : ℤ → ℂ) with w190810
  obtain ⟨hu, h₁⟩ := w657906 hτ
  have h₂ := w987514 h₁ hC.neg
  have hcast : (-C).map (Int.cast : ℤ → ℂ) = -w189078 := by
    ext i j
    simp [w189078]
  rw [hcast] at h₂
  have hfac : τ⁻¹ + w189078 = (w189078 * τ + 1) * τ⁻¹ := by
    rw [add_mul, one_mul, mul_assoc, mul_nonsing_inv _ hu, mul_one, add_comm]
  have hτ₂ : -τ⁻¹ + -w189078 = -((w189078 * τ + 1) * τ⁻¹) := by
    rw [← hfac, neg_add]
  have hP : IsUnit ((w189078 * τ + 1) * τ⁻¹).det := by
    rw [det_mul]
    exact w557112.mul (isUnit_nonsing_inv_det _ hu)
  have hτ₃ : -(-τ⁻¹ + -w189078)⁻¹ = τ * (w189078 * τ + 1)⁻¹ := by
    rw [hτ₂, w982323 hP, neg_neg, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hu]
  obtain ⟨k₁, hk₁, hθ₁⟩ := w964945 g τ hτ
  obtain ⟨k₂, hk₂, w657867⟩ := w964945 g _ h₂
  refine ⟨k₁ * k₂, ?_, ?_⟩
  · have hd : τ.det * τ⁻¹.det = 1 := by
      rw [← det_mul, mul_nonsing_inv _ hu, det_one]
    have hI : (-I) ^ Fintype.card (Fin g) * I ^ Fintype.card (Fin g) = 1 := by
      rw [← mul_pow]
      simp
    rw [mul_pow, hk₁, hk₂, hτ₂, smul_neg, neg_neg, ← neg_smul, det_smul, det_smul, det_mul]
    linear_combination (τ.det * τ⁻¹.det * (w189078 * τ + 1).det) * hI + (w189078 * τ + 1).det * hd
  · have ht := w691553 g _ h₁ (-C) hC.neg 0 0
    rw [hcast] at ht
    have hk : ((0 : Fin g → ℝ) + (-C).map (Int.cast : ℤ → ℝ) *ᵥ (0 : Fin g → ℝ) +
        fun j => (((-C) j j : ℤ) : ℝ) / 2) = 0 + fun j => (((-B j j : ℤ)) : ℝ) := by
      funext j
      simp only [Pi.add_apply, Pi.zero_apply, mulVec_zero, zero_add, add_zero, C,
        Matrix.neg_apply, Matrix.smul_apply, Int.cast_neg]
      rw [two_nsmul]
      push_cast
      ring
    have hs := (hshift (-τ⁻¹) 0 0 fun j => -B j j).2
    rw [← hτ₃, w657867, neg_zero, ht, hk, hs, hθ₁]
    simp
    ring

private theorem w723625 :
    w365219 (I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 0 0 ≠ 0 := by
  set f : (Fin g → ℤ) → ℝ := fun n => Real.exp (-(Real.pi * ∑ j, ((n j : ℝ) + 0) ^ 2)) with hf
  have w220495 : ∀ n : Fin g → ℤ,
      exp (Real.pi * I * ((w905737 n + 0) ⬝ᵥ (I • (1 : Matrix (Fin g) (Fin g) ℂ)) *ᵥ
          (w905737 n + 0)) + 2 * Real.pi * I * ((w905737 n + 0) ⬝ᵥ (0 + 0))) =
        ((f n : ℝ) : ℂ) := by
    intro n
    rw [hf, Complex.ofReal_exp]
    congr 1
    simp only [add_zero, dotProduct_zero, mul_zero, smul_mulVec, one_mulVec]
    rw [dotProduct_smul, smul_eq_mul]
    simp only [w905737, dotProduct]
    push_cast
    simp only [sq]
    linear_combination (↑Real.pi * ∑ j, (n j : ℂ) * (n j : ℂ)) * I_sq
  have hsum : Summable f := by
    have w728137 := w115111.w402575 (g := g)
      (fun _ n => Real.exp (-(Real.pi * ((n : ℝ) + 0) ^ 2))) (fun _ _ => (Real.exp_pos _).le)
      fun _ => w115111.w142034 Real.pi_pos 0
    refine w728137.congr fun n => ?_
    simp only [hf]
    rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  have hpos : 0 < ∑' n, f n := hsum.tsum_pos (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  have heq : w365219 (I • (1 : Matrix (Fin g) (Fin g) ℂ)) 0 0 0 = ((∑' n, f n : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    unfold w365219
    exact tsum_congr w220495
  rw [heq]
  exact_mod_cast hpos.ne'

private theorem w869520 : w137641 (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul I, ?_⟩
  have h1 : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [h1]
  exact Matrix.PosDef.one

private theorem w100698 {B : Matrix (Fin g) (Fin g) ℤ}
    (hB : B.IsSymm) : fromBlocks 1 0 (2 • B) 1 ∈ symplecticGroup (Fin g) ℤ :=
  SymplecticGroup.fromBlocks_mem_iff.2
    ⟨by rw [transpose_one, Matrix.one_mul, Matrix.mul_one, transpose_smul, hB.eq], by simp,
      by simp⟩

private theorem w503138 (B : Matrix (Fin g) (Fin g) ℤ) :
    w823174 2 (fromBlocks 1 0 (2 • B) 1) := by
  intro i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [-nsmul_eq_mul, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply]

theorem w810078 : w088674 := by
  intro g B hB
  set γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := fromBlocks 1 0 (2 • B) 1 with w228540
  have hγ : γ ∈ symplecticGroup (Fin g) ℤ := w100698 hB
  have h2 : w823174 2 γ := w503138 B
  set τ : Matrix (Fin g) (Fin g) ℂ := I • 1 with w357142
  have hτ : w137641 τ := w869520
  refine ⟨τ, hτ, ?_⟩
  obtain ⟨s, -, hs⟩ := w497556 hγ h2 hτ
  refine ⟨s, hs, ?_⟩
  have hden : w105714 γ τ = (2 • B).map (Int.cast : ℤ → ℂ) * τ + 1 := by
    simp [w105714, γ, fromBlocks_map]
  have hact : w004090 γ τ = τ * ((2 • B).map (Int.cast : ℤ → ℂ) * τ + 1)⁻¹ := by
    rw [w004090, hden]
    simp [γ, fromBlocks_map]
  have w557112 : IsUnit (w105714 γ τ).det := (w998996 g γ hγ τ hτ).1
  rw [hden] at w557112
  obtain ⟨κ, hκ, hθ⟩ := w271422 hτ hB w557112
  have h0 := hs 0
  simp only [mulVec_zero, zero_dotProduct, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h0
  rw [hact, ← w090741, hθ, w090741] at h0
  have w713276 : w365219 τ 0 0 0 ≠ 0 := w723625
  have w954428 : s = κ := (mul_right_cancel₀ w713276 h0).symm
  rw [hden, w954428, hκ]

end w439130.w611278

