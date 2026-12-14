module
public import P.M57805

public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

private theorem w179637 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (w : Fin g → ℂ) :
    (star w ⬝ᵥ τ *ᵥ w).im =
      (fun i => (w i).re) ⬝ᵥ τ.map Complex.im *ᵥ (fun i => (w i).re) +
        (fun i => (w i).im) ⬝ᵥ τ.map Complex.im *ᵥ (fun i => (w i).im) := by
  have hs : ∀ i j, τ j i = τ i j := fun i j => by
    simpa using congrFun (congrFun hτ i) j
  have key : ∑ i, ∑ j, (τ i j).re * ((w i).re * (w j).im - (w i).im * (w j).re) = 0 := by
    have h : ∑ i, ∑ j, (τ i j).re * ((w i).im * (w j).re) =
        ∑ i, ∑ j, (τ i j).re * ((w i).re * (w j).im) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hs]; ring
    simp only [mul_sub, Finset.sum_sub_distrib, h, sub_self]
  have expand : (star w ⬝ᵥ τ *ᵥ w).im = ∑ i, ∑ j,
      ((τ i j).re * ((w i).re * (w j).im - (w i).im * (w j).re) +
        ((w i).re * ((τ i j).im * (w j).re) + (w i).im * ((τ i j).im * (w j).im))) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Complex.im_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    ring
  rw [expand]
  simp only [Finset.sum_add_distrib, key, zero_add, dotProduct, mulVec, Matrix.map_apply,
    Finset.mul_sum]

private theorem w940627 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    {w : Fin g → ℂ} (hw : w ≠ 0) : 0 < (star w ⬝ᵥ τ *ᵥ w).im := by
  rw [w179637 hτ.1]
  have h0 := hτ.2.posSemidef.dotProduct_mulVec_nonneg
  have w795422 := h0 (fun i => (w i).re)
  have w588651 := h0 (fun i => (w i).im)
  rw [star_trivial] at w795422 w588651
  by_cases hr : (fun i => (w i).re) = 0
  · have hi : (fun i => (w i).im) ≠ 0 := by
      intro hi
      apply hw
      funext i
      exact Complex.ext (congrFun hr i) (congrFun hi i)
    have hp := hτ.2.dotProduct_mulVec_pos hi
    rw [star_trivial] at hp
    linarith
  · have hp := hτ.2.dotProduct_mulVec_pos hr
    rw [star_trivial] at hp
    linarith

private theorem w248938 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) :
    IsUnit τ.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨w, hw, w351924⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h := w940627 hτ hw
  rw [w351924, dotProduct_zero, Complex.zero_im] at h
  exact lt_irrefl _ h

private theorem w338979 (A : Matrix (Fin g) (Fin g) ℂ) (x : Fin g → ℝ) :
    ((fun j => (x j : ℂ)) ⬝ᵥ A *ᵥ fun j => (x j : ℂ)).im = x ⬝ᵥ A.map Complex.im *ᵥ x := by
  simp only [dotProduct, mulVec, Complex.im_sum, Matrix.map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem w591938 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) :
    w137641 (-τ⁻¹) := by
  have hu := w248938 hτ
  have hs : (-τ⁻¹).IsSymm := hτ.1.inv.neg
  refine ⟨hs, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_⟩
  · ext i j
    simp only [conjTranspose_apply, Matrix.map_apply, star_trivial]
    exact congrArg Complex.im (congrFun (congrFun hs i) j)
  · rw [star_trivial, ← w338979]
    set w972207 : Fin g → ℂ := fun j => (x j : ℂ)
    have w351924 : τ *ᵥ (τ⁻¹ *ᵥ w972207) = w972207 := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    have hw : τ⁻¹ *ᵥ w972207 ≠ 0 := by
      intro h0
      apply hx
      funext j
      have h := congrFun w351924 j
      rw [h0, mulVec_zero] at h
      simpa [w972207] using h.symm
    have w254445 : star w972207 = w972207 := by
      funext j
      simp [w972207]
    have h : w972207 ⬝ᵥ (-τ⁻¹) *ᵥ w972207 = -star (star (τ⁻¹ *ᵥ w972207) ⬝ᵥ τ *ᵥ (τ⁻¹ *ᵥ w972207)) := by
      rw [neg_mulVec, dotProduct_neg, ← star_dotProduct_star, star_star, w351924, w254445]
    rw [h, Complex.neg_im, Complex.star_def, Complex.conj_im, neg_neg]
    exact w940627 hτ hw

private theorem w709055 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    {B : Matrix (Fin g) (Fin g) ℤ} (hB : B.IsSymm) : w137641 (τ + B.map (Int.cast : ℤ → ℂ)) := by
  refine ⟨hτ.1.add (hB.map _), ?_⟩
  have h : (τ + B.map (Int.cast : ℤ → ℂ)).map Complex.im = τ.map Complex.im := by
    ext i j
    simp
  rw [h]
  exact hτ.2

private theorem w871478 {A : Matrix (Fin g) (Fin g) ℂ} (h : IsUnit A.det) :
    (-A)⁻¹ = -A⁻¹ :=
  inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _ h])

section w750862

variable {M : ℕ} {C : Matrix (Fin g) (Fin g) ℤ} {C' : Fin g → Fin g → ℤ}
  {β : Fin g → ℝ} {b : Fin g → ℤ}

private theorem w872178 (hC : ∀ i j, C i j = 2 * M ^ 2 * C' i j)
    (hβ : ∀ j, (M : ℝ) * β j = b j) :
    C.map (Int.cast : ℤ → ℝ) *ᵥ β =
      fun i => ((2 * M * ∑ j, C' i j * b j : ℤ) : ℝ) := by
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply, hC]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hβ j]
  ring

private theorem w732296 (hC : ∀ i j, C i j = 2 * M ^ 2 * C' i j)
    (hβ : ∀ j, (M : ℝ) * β j = b j) :
    ∃ k : Fin g → ℤ, (C.map (Int.cast : ℤ → ℝ) *ᵥ β +
        fun j => (C j j : ℝ) / 2) = (fun j => (k j : ℝ)) ∧
      ∃ m : ℤ, (β ⬝ᵥ fun j => (k j : ℝ)) = m := by
  refine ⟨fun i => 2 * M * (∑ j, C' i j * b j) + M ^ 2 * C' i i, ?_,
    ∑ i, b i * (2 * ∑ j, C' i j * b j + M * C' i i), ?_⟩
  · rw [w872178 hC hβ]
    funext i
    simp only [Pi.add_apply, hC]
    push_cast
    ring
  · simp only [dotProduct]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hβ i]
    ring

private theorem w253380 (hC : ∀ i j, C i j = 2 * M ^ 2 * C' i j)
    (hβ : ∀ j, (M : ℝ) * β j = b j) :
    ∃ n : ℤ, (β ⬝ᵥ C.map (Int.cast : ℤ → ℝ) *ᵥ β) +
      (β ⬝ᵥ fun j => (C j j : ℝ)) = 2 * n := by
  refine ⟨∑ i, b i * (∑ j, C' i j * b j + M * C' i i), ?_⟩
  rw [w872178 hC hβ]
  simp only [dotProduct, ← Finset.sum_add_distrib, hC]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hβ i]
  ring

end w750862

private theorem w047738 {x y : ℝ} {n : ℤ} (h : x + y = 2 * n) :
    exp (-(Real.pi * I * ((x : ℂ) + (y : ℂ)))) = 1 := by
  have e : -(Real.pi * I * ((x : ℂ) + (y : ℂ))) = ((-n : ℤ) : ℂ) * (2 * Real.pi * I) := by
    rw [← Complex.ofReal_add, h]
    push_cast
    ring
  rw [e, Complex.exp_int_mul_two_pi_mul_I]

private theorem w507002 (m : ℤ) : exp (2 * Real.pi * I * ((m : ℝ) : ℂ)) = 1 := by
  rw [show 2 * Real.pi * I * ((m : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

theorem w441595 : w334181 := by
  intro hinv w592256 hsym g M _ hM
  obtain ⟨hshift, hneg, hconst⟩ := hsym g
  refine ⟨2 * M ^ 2, by positivity, fun C hC hL τ hτ => ?_⟩
  choose C' hC' using hL
  have w929843 : ∀ i j, (-C) i j = 2 * (M : ℤ) ^ 2 * (-C') i j := fun i j => by
    rw [neg_apply, hC' i j]
    push_cast
    simp only [Pi.neg_apply]
    ring
  set w189078 : Matrix (Fin g) (Fin g) ℂ := C.map (Int.cast : ℤ → ℂ)
  have hu := w248938 hτ
  have h₁ := w591938 hτ
  have h₂ := w709055 h₁ hC.neg
  have hcast : (-C).map (Int.cast : ℤ → ℂ) = -w189078 := by
    ext i j
    simp [w189078]
  rw [hcast] at h₂
  have hfac : τ⁻¹ + w189078 = (w189078 * τ + 1) * τ⁻¹ := by
    rw [add_mul, one_mul, mul_assoc, mul_nonsing_inv _ hu, mul_one, add_comm]
  have hτ₂ : -τ⁻¹ + -w189078 = -((w189078 * τ + 1) * τ⁻¹) := by
    rw [← hfac, neg_add]
  have hu₂ := w248938 h₂
  have w557112 : IsUnit (w189078 * τ + 1).det := by
    rw [hτ₂, det_neg, det_mul] at hu₂
    exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right hu₂)
  have hP : IsUnit ((w189078 * τ + 1) * τ⁻¹).det := by
    rw [det_mul]
    exact w557112.mul (isUnit_nonsing_inv_det _ hu)
  have hτ₃ : -(-τ⁻¹ + -w189078)⁻¹ = τ * (w189078 * τ + 1)⁻¹ := by
    rw [hτ₂, w871478 hP, neg_neg, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hu]
  have h₃ := w591938 h₂
  rw [hτ₃] at h₃
  obtain ⟨k₁, hk₁, hθ₁⟩ := hinv g τ hτ
  obtain ⟨k₂, hk₂, w657867⟩ := hinv g _ h₂
  refine ⟨w557112, h₃, k₁ * k₂, ?_, fun c => ?_⟩
  · have hd : τ.det * τ⁻¹.det = 1 := by
      rw [← det_mul, mul_nonsing_inv _ hu, det_one]
    have hI : (-I) ^ Fintype.card (Fin g) * I ^ Fintype.card (Fin g) = 1 := by
      rw [← mul_pow]
      simp
    rw [mul_pow, hk₁, hk₂, hτ₂, smul_neg, neg_neg, ← neg_smul, det_smul, det_smul, det_mul]
    linear_combination (τ.det * τ⁻¹.det * (w189078 * τ + 1).det) * hI + (w189078 * τ + 1).det * hd
  · rw [hconst, hconst, ← hτ₃, w657867]
    set α : Fin g → ℝ := fun j => ((c.1 j : ℕ) : ℝ) / M
    set β : Fin g → ℝ := fun j => ((c.2 j : ℕ) : ℝ) / M
    have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hβ : ∀ j, (M : ℝ) * β j = (((c.2 j : ℕ) : ℤ) : ℝ) := fun j => by
      simp only [β, Int.cast_natCast]
      field_simp
    obtain ⟨k, hk, m, hm⟩ := w732296 w929843 hβ
    obtain ⟨n, hn⟩ := w253380 w929843 hβ
    have ht := w592256 g _ h₁ (-C) hC.neg β (-α)
    rw [hcast] at ht
    rw [ht, add_assoc, hk, (hshift _ β (-α) k).2, hm, hθ₁, hneg, w047738 hn,
      w507002]
    have he : exp (2 * Real.pi * I * ((α ⬝ᵥ β : ℝ) : ℂ)) *
        exp (2 * Real.pi * I * ((β ⬝ᵥ -α : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, dotProduct_neg, dotProduct_comm β α, Complex.ofReal_neg,
        show 2 * Real.pi * I * ((α ⬝ᵥ β : ℝ) : ℂ) + 2 * Real.pi * I * -((α ⬝ᵥ β : ℝ) : ℂ) = 0 by
          ring, Complex.exp_zero]
    linear_combination (k₁ * k₂ * w912210 τ α β) * he

end w439130.w611278
