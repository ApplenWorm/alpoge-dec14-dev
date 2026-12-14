import P.M12865
import P.M49325
import P.M06372
import P.M04962

namespace w595962

open w242173.K Matrix w439130.w611278 MvPolynomial

variable {g : ℕ} {ι : Type} [Fintype ι] {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem w100347.shift (h : w100347 f Λ) (v : Fin g → ℂ) : w100347 (fun z => f (z + v)) Λ := by
  obtain ⟨K, hK, cover⟩ := h.compact
  refine ⟨h.differentiable.comp (differentiable_id.add_const v), fun _ => h.ne_zero _, fun z t c e => ?_,
    fun z w => by rw [h.fibre, add_sub_add_right_eq_sub], K, hK, cover⟩
  rw [fderiv_comp_add_right] at e
  exact h.w808836 _ _ _ e

private theorem w886795 (h : w421579 Ω) (w : Fin g → ℂ) : ∃ d : ℂ, d ≠ 0 ∧ ∀ b : w529675 (Fin g) 2,
    w352600 2 Ω ((2 : ℂ) • w) b = d * w855666 b * w619250 2 Ω w b := by
  obtain ⟨P, hP⟩ := h.w867373
  obtain ⟨a, rfl⟩ := P.surjective w
  obtain ⟨c, c₀, hc⟩ := w717270 h a
  obtain ⟨d, d₀, hd⟩ := w637125 (M := 2) h ((2 : ℝ) • a)
  refine ⟨d * c, mul_ne_zero d₀ c₀, fun b => ?_⟩
  have e := hd b
  rw [w371225, Complex.ofReal_ofNat, hc, Pi.smul_apply, smul_eq_mul] at e
  rw [hP, w352600, e]
  ring

private theorem w525771 (h : w421579 Ω) (h' : w421579 Ω') (w w' : Fin g → ℂ) :
    w807951 2 Ω Ω' ((2 : ℂ) • w) ((2 : ℂ) • w') ↔ ∃ a : ℂ, w619250 2 Ω w = a • w619250 2 Ω' w' := by
  obtain ⟨d, d₀, hd⟩ := w886795 h w
  obtain ⟨d', d₁, hd'⟩ := w886795 h' w'
  constructor
  · rintro ⟨κ, w568087, e⟩
    refine ⟨d' / (κ * d), funext fun b => ?_⟩
    have e₁ := congrFun e b
    have n : w855666 b ≠ 0 := w384488 _
    rw [Pi.smul_apply, hd, hd', smul_eq_mul] at e₁
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero w568087 d₀)]
    exact mul_left_cancel₀ n (by linear_combination -e₁)
  · rintro ⟨a, e⟩
    have a₀ : a ≠ 0 := fun o => (w177399 h).ne_zero w (by rw [e, o, zero_smul])
    refine ⟨d' / (d * a), div_ne_zero d₁ (mul_ne_zero d₀ a₀), funext fun b => ?_⟩
    rw [Pi.smul_apply, hd, hd', e, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp

theorem w431049 : w009592 := by
  intro g Ω Ω' h h' k
  have w755921 (z : Fin g → ℂ) : (2 : ℂ) • (2 : ℂ)⁻¹ • z = z := smul_inv_smul₀ two_ne_zero z
  have k₁ (w) : ∃ w', ∃ a : ℂ, w619250 2 Ω w = a • w619250 2 Ω' w' := by
    obtain ⟨z', e⟩ := k ((2 : ℂ) • w)
    exact ⟨_, (w525771 h h' w _).1 (w755921 z' ▸ e)⟩
  obtain ⟨v, w573381⟩ := k₁ 0
  obtain ⟨T, -, hT⟩ := (w177399 h).w226178 ((w177399 h').shift v)
    (fun w => by
      obtain ⟨w', e⟩ := k₁ w
      exact ⟨w' - v, by rwa [sub_add_cancel]⟩) (by rwa [zero_add])
  refine ⟨LinearMap.toMatrix' T.toLinearMap, (2 : ℂ) • v, fun z => ?_⟩
  have e := (w525771 h h' _ _).2 (hT ((2 : ℂ)⁻¹ • z))
  rwa [smul_add, map_smul, w755921, w755921, ← LinearEquiv.coe_toLinearMap, ← LinearMap.toMatrix'_mulVec] at e

end w595962
