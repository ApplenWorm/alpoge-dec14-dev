import P.M96084
import P.M20817
import P.M32865
import P.M83496
import P.M48087
import P.M12866

set_option autoImplicit false

noncomputable section
namespace w810138.N
open w439130.w611278 Matrix Complex

variable {g : ℕ}

theorem v394629 {ν : Matrix (Fin g) (Fin g) ℝ} (d : Fin g → ℝ) (h1 : ∀ i, ν i i = 1) (h2 : ∀ i j, j < i → ν i j = 0)
    {i : Fin g} (hi : (i : ℕ) = 0) : (νᵀ * diagonal d * ν) i i = d i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [h1]
  · intro k _ hk
    rw [h2 k i (Fin.lt_def.2 (by have := Fin.val_ne_of_ne hk; omega)), mul_zero]
  · simp

theorem w083346 (B : Matrix (Fin g) (Fin g) ℤ) (hB : B.IsSymm) : ∃ γ ∈ symplecticGroup (Fin g) ℤ,
    ∀ τ : w300491 g, w078386 γ τ = τ + B.map (Int.cast : ℤ → ℂ) := by
  refine ⟨fromBlocks 1 B 0 1, ?_, fun τ => ?_⟩
  · rw [SymplecticGroup.mem_iff, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, hB.eq]
    simp
  · simp [w078386, w067932, w072645]

theorem w638563 (τ : w300491 g) (hτ : τ ∈ w499241 g) : ∃ γ : w467740 g, w794850 (v089970 γ.1 τ) := by
  have hA := w998996 g
  obtain ⟨γ₀, m₀, hmax⟩ := w484844 g τ hτ
  have s₀ := (hA γ₀ m₀ τ hτ).2.1
  obtain ⟨U, hU, ν, d, w630743, w367541, w030712, w437510, w908106, w851291⟩ := w606751.w153885.w143845 g _ s₀.2
  obtain ⟨γ₁, m₁, e₁⟩ := w606751.w153885.w812679 g U hU
  have m₁' := mul_mem m₁ m₀
  have s₁ := (hA _ m₁' τ hτ).2.1
  obtain ⟨γ₂, m₂, e₂⟩ := w083346 (Matrix.of fun i j => -round (w078386 (γ₁ * γ₀) τ i j).re)
    (Matrix.IsSymm.ext fun i j => by simp only [Matrix.of_apply, s₁.1.apply i j])
  have m₂' := mul_mem m₂ m₁'
  have s₂ := (hA _ m₂' τ hτ).2.1
  have f₂ := ((hA _ m₁' τ hτ).2.2 γ₂ m₂).trans (e₂ _)
  have i₂ : (w078386 (γ₂ * (γ₁ * γ₀)) τ).map im = w606751.w153885.congr U ((w078386 γ₀ τ).map im) := by
    have f₁ : w078386 (γ₁ * γ₀) τ = _ := ((hA _ m₀ τ hτ).2.2 γ₁ m₁).trans (e₁ _)
    ext i j
    rw [f₂, Matrix.map_apply, Matrix.add_apply, add_im, Matrix.map_apply, intCast_im, add_zero, f₁]
    simp [w606751.w153885.congr, Matrix.mul_apply, im_sum]
  have r₂ : ∀ i j, |(w078386 (γ₂ * (γ₁ * γ₀)) τ i j).re| ≤ 1 / 2 := fun i j => by
    rw [f₂, Matrix.add_apply, add_re, Matrix.map_apply, intCast_re, Matrix.of_apply, Int.cast_neg, ← sub_eq_add_neg]
    exact abs_sub_round _
  refine ⟨⟨_, m₂'⟩, s₂, r₂, ν, d, w630743, w367541, w030712, w437510, w908106, fun i hi => ?_, i₂.trans w851291⟩
  obtain ⟨g, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by have := i.2; omega⟩
  obtain rfl : i = 0 := Fin.ext hi
  obtain ⟨γ₃, m₃, e₃⟩ := w606751.w153885.w846762 g
  have h1 := w084149 m₃ s₂
  rw [show (w834333 γ₃ (w078386 (γ₂ * (γ₁ * γ₀)) τ)).det = _ from (e₃ _).1] at h1
  have h2 := hmax _ (mul_mem m₃ m₂')
  rw [(hA _ m₂' τ hτ).2.2 γ₃ m₃] at h2
  have h3 : ((w078386 (γ₂ * (γ₁ * γ₀)) τ).map im).det = ((w078386 γ₀ τ).map im).det := by
    have hd : (U.map (Int.cast : ℤ → ℝ)).det = (U.det : ℝ) := (Int.cast_det U).symm
    have hu : (U.det : ℝ) * U.det = 1 := by exact_mod_cast Int.isUnit_mul_self hU
    rw [i₂, w606751.w153885.congr, det_mul, det_mul, det_transpose, hd, mul_right_comm, hu, one_mul]
  have h4 := s₂.2.det_pos
  have h5 : d 0 = (w078386 (γ₂ * (γ₁ * γ₀)) τ 0 0).im :=
    (v394629 d w630743 w367541 rfl).symm.trans (congrFun (congrFun (i₂.trans w851291) 0) 0).symm
  have w911673 := abs_le.1 (r₂ 0 0)
  have h7 := w437510 0
  rw [← h3] at h2
  change ((w412481 γ₃ _).map im).det ≤ _ at h2
  rw [Complex.sq_norm, normSq_apply, ← h5] at h1
  generalize (w078386 (γ₂ * (γ₁ * γ₀)) τ 0 0).re = x at h1 w911673
  have w376869 : 1 ≤ x * x + d 0 * d 0 := by
    by_contra hc
    have := mul_le_mul_of_nonneg_right h2 (add_nonneg (mul_self_nonneg x) (mul_self_nonneg (d 0)))
    nlinarith
  nlinarith

theorem w328104 {τ : w300491 g} (h : w794850 τ) : v354052 (1 / v040221 g) τ := by
  obtain ⟨hs, hr, ν, d, w630743, w367541, w030712, w437510, w908106, w271445, w851291⟩ := h
  obtain ⟨w747348, w583709, w462446⟩ := w439130.w056416.w652666.w975528 ⟨ν, d, w630743, w367541, w030712, w437510, w908106, w851291⟩
  have e : 1 / (v040221 g : ℝ) = 1 / (w439130.w056416.w158298 g : ℝ) / 2 := by
    rw [show v040221 g = 2 * w439130.w056416.w158298 g from rfl]; push_cast; ring
  have hp : (0 : ℝ) ≤ 1 / (w439130.w056416.w158298 g : ℝ) := by positivity
  rw [e]
  generalize 1 / (w439130.w056416.w158298 g : ℝ) = c at w747348 w583709 w462446 hp
  simp only [Matrix.map_apply] at w747348 w583709 w462446
  refine ⟨hs, fun i => ?_, fun i j => ?_, fun m => ?_, hr⟩
  · have h0 : (τ ⟨0, i.pos⟩ ⟨0, i.pos⟩).im = d ⟨0, i.pos⟩ :=
      (congrFun (congrFun w851291 _) _).trans (v394629 d w630743 w367541 rfl)
    have := w583709 ⟨0, i.pos⟩ i (Nat.zero_le _)
    nlinarith [w271445 ⟨0, i.pos⟩ rfl]
  · nlinarith [w462446 i j, mul_nonneg hp (abs_nonneg (τ i j).im)]
  · have h0 : 0 ≤ ∑ i, (τ i i).im * m i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hs.2.diag_pos (i := i)).le (sq_nonneg _)
    nlinarith [w747348 m, mul_nonneg hp h0]

theorem w518396 : w679189 := fun _ => ⟨w638563, fun _ => w328104⟩

end w810138.N
