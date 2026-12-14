module
public import P.M46447

@[expose] public section
namespace w387988

open UpperHalfPlane
open scoped MatrixGroups

private theorem w148894 {c d : ℤ} {τ : ℍ} (h : (c : ℂ) * τ + d = 0) : c = 0 ∧ d = 0 := by
  have w588651 := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at w588651
  have hc : c = 0 := by
    rcases mul_eq_zero.1 w588651 with hc | hc
    · exact_mod_cast hc
    · exact absurd hc τ.im_ne_zero
  subst hc
  refine ⟨rfl, ?_⟩
  simpa using h

private theorem w083025 (g : SL(2, ℤ)) (τ : ℍ) :
    ((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
  intro h
  obtain ⟨h0, h1⟩ := w148894 h
  have w557112 := g.2
  rw [Matrix.det_fin_two] at w557112
  simp [h0, h1] at w557112

private theorem w951965 (l : ℕ) (hl : 0 < l) (B : Option (Fin l)) :
    w893473 l B 1 0 = 0 ∧ w893473 l B 1 1 ≠ 0 := by
  cases B <;> simp [w893473, hl.ne']

private theorem w996397 {l : ℕ} (hl : 0 < l) (B : Option (Fin l)) (τ : ℍ) :
    ((w932128 l B τ : ℍ) : ℂ) =
      (((w893473 l B 0 0 : ℤ) : ℂ) * τ + ((w893473 l B 0 1 : ℤ) : ℂ)) /
        (((w893473 l B 1 0 : ℤ) : ℂ) * τ + ((w893473 l B 1 1 : ℤ) : ℂ)) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  cases B with
  | none =>
    have w588651 : 0 < ((l : ℂ) * τ).im := by
      simpa using mul_pos hl' τ.im_pos
    simp only [w932128, w893473]
    rw [ofComplex_apply_of_im_pos w588651]
    simp
  | some k =>
    have w588651 : 0 < (((τ : ℂ) + k.val) / l).im := by
      simpa using div_pos τ.im_pos hl'
    simp only [w932128, w893473]
    rw [ofComplex_apply_of_im_pos w588651]
    simp

private theorem w474251 (M N : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ)
    (hN : ((N 1 0 : ℤ) : ℂ) * z + ((N 1 1 : ℤ) : ℂ) ≠ 0) :
    (((M 0 0 : ℤ) : ℂ) * ((((N 0 0 : ℤ) : ℂ) * z + ((N 0 1 : ℤ) : ℂ)) /
        (((N 1 0 : ℤ) : ℂ) * z + ((N 1 1 : ℤ) : ℂ))) + ((M 0 1 : ℤ) : ℂ)) /
      (((M 1 0 : ℤ) : ℂ) * ((((N 0 0 : ℤ) : ℂ) * z + ((N 0 1 : ℤ) : ℂ)) /
        (((N 1 0 : ℤ) : ℂ) * z + ((N 1 1 : ℤ) : ℂ))) + ((M 1 1 : ℤ) : ℂ)) =
    ((((M * N) 0 0 : ℤ) : ℂ) * z + (((M * N) 0 1 : ℤ) : ℂ)) /
      ((((M * N) 1 0 : ℤ) : ℂ) * z + (((M * N) 1 1 : ℤ) : ℂ)) := by
  set D := ((N 1 0 : ℤ) : ℂ) * z + ((N 1 1 : ℤ) : ℂ) with hD
  have e : ∀ i : Fin 2, ((M i 0 : ℤ) : ℂ) * ((((N 0 0 : ℤ) : ℂ) * z + ((N 0 1 : ℤ) : ℂ)) / D) +
      ((M i 1 : ℤ) : ℂ) = ((((M * N) i 0 : ℤ) : ℂ) * z + (((M * N) i 1 : ℤ) : ℂ)) / D := by
    intro i
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    push_cast
    field_simp
    ring
  rw [e 0, e 1, div_div_div_cancel_right₀ hN]

theorem w734798 {l : ℕ} (hl : 0 < l) {B B' : Option (Fin l)} {g γ : SL(2, ℤ)}
    (h : w893473 l B * g.1 = γ.1 * w893473 l B') (τ : ℍ) :
    w932128 l B (g • τ) = γ • w932128 l B' τ := by
  have hB' : ((w893473 l B' 1 0 : ℤ) : ℂ) * τ + ((w893473 l B' 1 1 : ℤ) : ℂ) ≠ 0 := by
    obtain ⟨h0, h1⟩ := w951965 l hl B'
    simpa [h0] using h1
  apply UpperHalfPlane.ext
  rw [w996397 hl, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply,
    w996397 hl]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [w474251 _ _ _ (w083025 g τ), w474251 _ _ _ hB', h]

end w387988
