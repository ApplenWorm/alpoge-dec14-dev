import Mathlib
import P.M83901
import P.M40863

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.I

open scoped MatrixGroups

namespace w556020

noncomputable section

def w330734 (g : SL(2, ℤ)) (p : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![p 0 * (g 0 0 : ℂ) ^ 2 - p 1 * (g 0 0 : ℂ) * (g 0 1 : ℂ) + p 2 * (g 0 1 : ℂ) ^ 2,
    -2 * p 0 * (g 0 0 : ℂ) * (g 1 0 : ℂ) + p 1 * ((g 0 0 : ℂ) * (g 1 1 : ℂ) + (g 0 1 : ℂ) * (g 1 0 : ℂ))
      - 2 * p 2 * (g 0 1 : ℂ) * (g 1 1 : ℂ),
    p 0 * (g 1 0 : ℂ) ^ 2 - p 1 * (g 1 0 : ℂ) * (g 1 1 : ℂ) + p 2 * (g 1 1 : ℂ) ^ 2]

def w169917 (q : Fin 3 → ℚ) : Fin 3 → ℂ := fun j => (q j : ℂ)

theorem w546601 (p : Fin 3 → ℂ) :
    p = p 0 • w169917 ![1, 0, 0] + p 1 • w169917 ![0, 1, 0] + p 2 • w169917 ![0, 0, 1] := by
  ext j; fin_cases j <;> simp [w169917]

theorem w584437 (g : SL(2, ℤ)) (q : Fin 3 → ℚ) : w330734 g (w169917 q) = w169917 (push g q) := by
  ext j; fin_cases j <;> simp [w330734, push, w169917]

theorem w139576 (g : SL(2, ℤ)) (p q : Fin 3 → ℂ) : w330734 g (p + q) = w330734 g p + w330734 g q := by
  ext j; fin_cases j <;> simp [w330734] <;> ring

theorem w692844 (g : SL(2, ℤ)) (c : ℂ) (p : Fin 3 → ℂ) : w330734 g (c • p) = c • w330734 g p := by
  ext j; fin_cases j <;> simp [w330734] <;> ring

theorem w837301 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (p q : Fin 3 → ℂ) :
    w676125 θ (p + q) = w676125 θ p + w676125 θ q := by
  ext j; simp [w676125, Fin.sum_univ_three]; ring

theorem w237252 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (c : ℂ) (p : Fin 3 → ℂ) :
    w676125 θ (c • p) = c • w676125 θ p := by
  ext j; simp [w676125, Fin.sum_univ_three]; ring

theorem w781710 (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (q : Fin 3 → ℚ) :
    w676125 θ (w169917 q) = w169917 (θ q) := by
  have hq : q = q 0 • Pi.single 0 1 + q 1 • Pi.single 1 1 + q 2 • Pi.single 2 1 := by
    ext j; fin_cases j <;> simp
  have hθ : θ q = q 0 • θ (Pi.single 0 1) + q 1 • θ (Pi.single 1 1) + q 2 • θ (Pi.single 2 1) := by
    conv_lhs => rw [hq]
    simp only [map_add, map_smul]
  ext j
  rw [hθ]
  simp [w676125, w169917, Fin.sum_univ_three]

theorem w154577 (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (g h : SL(2, ℤ))
    (hyp : ∀ p, θ (push g p) = push h (θ p)) (p : Fin 3 → ℂ) :
    w676125 θ (w330734 g p) = w330734 h (w676125 θ p) := by
  rw [w546601 p]
  simp only [w139576, w692844, w837301, w237252, w584437, w781710, hyp]

theorem w459479 (c : ℂ) (p : Fin 3 → ℂ) (w : ℂ) : w108810 (c • p) w = c * w108810 p w := by
  simp [w108810]; ring

theorem w306403 (g : SL(2, ℤ)) : (g 0 0 : ℂ) * (g 1 1 : ℂ) - (g 0 1 : ℂ) * (g 1 0 : ℂ) = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  have h' : ((g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℤ) : ℂ) = 1 := by rw [h]; simp
  push_cast at h'
  exact h'

theorem w644064 (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ v017302) : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h
  have w588651 := congrArg Complex.im h
  have w795422 := congrArg Complex.re h
  have hz' : 0 < z.im := hz
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at w588651
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul,
    sub_zero, Complex.zero_re] at w795422
  have hc : (g 1 0 : ℝ) = 0 := by
    rcases mul_eq_zero.mp w588651 with h1 | h1
    · exact h1
    · linarith
  rw [hc, zero_mul, zero_add] at w795422
  have w557112 := g.det_coe
  rw [Matrix.det_fin_two] at w557112
  have hc' : g 1 0 = 0 := by exact_mod_cast hc
  have hd' : g 1 1 = 0 := by exact_mod_cast w795422
  rw [hc', hd'] at w557112
  simp at w557112

theorem w552421 (g : SL(2, ℤ)) {z : ℂ} (hz : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0) :
    (![w091073 g z ^ 2, -2 * w091073 g z, 1] : Fin 3 → ℂ) =
      (((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 2)⁻¹ • w330734 g ![z ^ 2, -2 * z, 1] := by
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = (g 1 0 : ℂ) * z + (g 1 1 : ℂ) := ⟨_, rfl⟩
  have hm : w091073 g z = ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) / D := by rw [hD]; rfl
  rw [← hD] at hz ⊢
  rw [hm]
  ext j; fin_cases j
  · simp only [w330734, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta]
    field_simp
    ring
  · simp only [w330734, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.mk_one]
    field_simp
    rw [hD]
    ring
  · simp only [w330734, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk]
    field_simp
    rw [hD]
    ring

theorem w575518 (h : SL(2, ℤ)) (p : Fin 3 → ℂ) {w : ℂ}
    (hw : (h 1 0 : ℂ) * w + (h 1 1 : ℂ) ≠ 0) :
    w108810 (w330734 h p) (w091073 h w) * ((h 1 0 : ℂ) * w + (h 1 1 : ℂ)) ^ 2 = w108810 p w := by
  have hd := w306403 h
  have e0 : ∀ Z : ℂ, w108810 (w330734 h p) Z =
      p 0 * ((h 0 0 : ℂ) - (h 1 0 : ℂ) * Z) ^ 2 +
        p 1 * ((h 1 1 : ℂ) * Z - (h 0 1 : ℂ)) * ((h 0 0 : ℂ) - (h 1 0 : ℂ) * Z) +
          p 2 * ((h 1 1 : ℂ) * Z - (h 0 1 : ℂ)) ^ 2 := by
    intro Z; simp [w108810, w330734]; ring
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = (h 1 0 : ℂ) * w + (h 1 1 : ℂ) := ⟨_, rfl⟩
  have hm : w091073 h w = ((h 0 0 : ℂ) * w + (h 0 1 : ℂ)) / D := by rw [hD]; rfl
  rw [← hD] at hw ⊢
  have e1 : (h 0 0 : ℂ) - (h 1 0 : ℂ) * w091073 h w = 1 / D := by
    rw [hm, eq_div_iff hw, sub_mul, mul_assoc, div_mul_cancel₀ _ hw, hD]
    linear_combination hd
  have e2 : (h 1 1 : ℂ) * w091073 h w - (h 0 1 : ℂ) = w / D := by
    rw [hm, eq_div_iff hw, sub_mul, mul_assoc, div_mul_cancel₀ _ hw, hD]
    linear_combination w * hd
  rw [e0, e1, e2]
  simp only [w108810]
  field_simp

theorem w813979 (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (g h : SL(2, ℤ))
    (hyp : ∀ p, θ (push g p) = push h (θ p)) {z w : ℂ}
    (hz : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0) (hw : (h 1 0 : ℂ) * w + (h 1 1 : ℂ) ≠ 0) :
    w760293 θ (w091073 g z) (w091073 h w) * (((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 2 *
      ((h 1 0 : ℂ) * w + (h 1 1 : ℂ)) ^ 2) = w760293 θ z w := by
  unfold w760293
  rw [w552421 g hz, w237252, w154577 θ g h hyp, w459479, ← w575518 h _ hw]
  field_simp

theorem w101440 (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ v017302) :
    w988920 (w091073 g z) = ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 12 * w988920 z := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  have hτ : (τ : ℂ) = z := rfl
  have h1 := w099071.I.w523531 g τ
  have h2 := (w099071.J.w789446.w076011 g τ).2
  rw [hτ] at h1 h2
  unfold w988920
  rw [h1, UpperHalfPlane.ofComplex_apply, ← hτ, UpperHalfPlane.ofComplex_apply, h2, hτ]

theorem w309571 : w318365 := by
  intro θ g h hyp z hz w hw
  have w101753 := w644064 g hz
  have w376021 := w644064 h hw
  have hP := w813979 θ g h hyp w101753 w376021
  unfold w389865
  rw [w101440 g hz, w101440 h hw, ← hP]
  ring

end

end w556020

theorem w673297 : w318365 := w556020.w309571

end w099071.I
