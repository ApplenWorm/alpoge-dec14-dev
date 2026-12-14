module
public import P.M78551
public import P.M89171
public import P.M29212

@[expose] public section

namespace w387988.v752461

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

noncomputable def w071800 (g : SL(2, ℤ)) (τ : ℍ) : ℂ := (g 1 0 : ℂ) * τ + g 1 1

private lemma w292934 (g : SL(2, ℤ)) (τ : ℍ) :
    w071800 g τ * ((g • τ : ℍ) : ℂ) = (g 0 0 : ℂ) * τ + g 0 1 ∧ w071800 g τ ≠ 0 := by
  have h1 := coe_specialLinearGroup_apply g τ
  simp only [algebraMap_int_eq, eq_intCast, ofReal_intCast] at h1
  have hf : w071800 g τ ≠ 0 := by
    intro h
    have h2 : ((g • τ : ℍ) : ℂ) = 0 := by
      rw [h1]
      simp only [w071800] at h
      rw [h, div_zero]
    have h3 := (g • τ).im_pos
    rw [← UpperHalfPlane.coe_im, h2, zero_im] at h3
    exact lt_irrefl _ h3
  refine ⟨?_, hf⟩
  rw [h1, w071800]
  exact mul_div_cancel₀ _ hf

private lemma w625921 {R : Type*} [CommRing R] (g : SL(2, ℤ)) :
    (g 0 0 : R) * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  exact_mod_cast congrArg (Int.cast : ℤ → R) h

private lemma w793881 (g : SL(2, ℤ)) (τ : ℍ) (x : ℂ) :
    x ∈ (w177084 (g • τ)).lattice ↔ w071800 g τ * x ∈ (w177084 τ).lattice := by
  obtain ⟨key, hf⟩ := w292934 g τ
  have w557112 : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := w625921 g
  simp only [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨m * g 1 1 + n * g 0 1, m * g 1 0 + n * g 0 0, ?_⟩
    change _ = w071800 g τ * (m * 1 + n * ((g • τ : ℍ) : ℂ))
    push_cast
    simp only [w071800] at key ⊢
    change (_ : ℂ) * 1 + _ * (τ : ℂ) = _
    linear_combination (-(n : ℂ)) * key
  · rintro ⟨m, n, h⟩
    change (m : ℂ) * 1 + n * (τ : ℂ) = w071800 g τ * x at h
    refine ⟨g 0 0 * m - g 0 1 * n, g 1 1 * n - g 1 0 * m, ?_⟩
    change _ * 1 + _ * ((g • τ : ℍ) : ℂ) = x
    apply mul_left_cancel₀ hf
    rw [← h]
    push_cast
    simp only [w071800] at key ⊢
    linear_combination ((g 1 1 : ℂ) * n - g 1 0 * m) * key + ((m : ℂ) + n * τ) * w557112

private lemma w885442 (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ))
    (v : Fin 2 → ZMod p) (τ : ℍ) :
    ∃ ℓ ∈ (w177084 τ).lattice, w071800 g τ *
      w030968 p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) = w030968 p v τ + ℓ := by
  have : NeZero p := ⟨(w571196 p).ne_zero⟩
  obtain ⟨key, -⟩ := w292934 g τ
  set w := (g.1.map ((↑) : ℤ → ZMod p)).mulVec v with hw
  have hw0 : w 0 = (g 0 0 : ZMod p) * v 0 + (g 0 1 : ZMod p) * v 1 := by
    simp [hw]
  have hw1 : w 1 = (g 1 0 : ZMod p) * v 0 + (g 1 1 : ZMod p) * v 1 := by
    simp [hw]
  have w557112 : (g 0 0 : ZMod p) * g 1 1 - g 0 1 * g 1 0 = 1 := w625921 g
  have e1 : (p : ℤ) ∣ ((w 0).val : ℤ) * g 1 1 - ((w 1).val : ℤ) * g 0 1 - (v 0).val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id, hw0, hw1]
    linear_combination v 0 * w557112
  have e2 : (p : ℤ) ∣ ((w 0).val : ℤ) * g 1 0 - ((w 1).val : ℤ) * g 0 0 + (v 1).val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id, hw0, hw1]
    linear_combination (-v 1) * w557112
  obtain ⟨k, hk⟩ := e1
  obtain ⟨l, hl⟩ := e2
  have hk' : ((w 0).val : ℂ) * g 1 1 - ((w 1).val : ℂ) * g 0 1 - (v 0).val = p * k := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hk
  have hl' : ((w 0).val : ℂ) * g 1 0 - ((w 1).val : ℂ) * g 0 0 + (v 1).val = p * l := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hl
  have hp : (p : ℂ) * (p : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (w571196 p).ne_zero)
  refine ⟨k * 1 + l * τ, PeriodPair.mem_lattice.2 ⟨k, l, rfl⟩, ?_⟩
  simp only [w030968, w071800, div_eq_mul_inv] at key ⊢
  linear_combination (-((w 1).val : ℂ) * (p : ℂ)⁻¹) * key + (p : ℂ)⁻¹ * hk' +
    ((τ : ℂ) * (p : ℂ)⁻¹) * hl' + ((k : ℂ) + l * τ) * hp

theorem w556463 (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ) :
    w102959 p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) =
      w071800 g τ ^ 2 * w102959 p v τ := by
  obtain ⟨-, hf⟩ := w292934 g τ
  obtain ⟨w269974, -, -⟩ := w780898 (w177084 τ) (w177084 (g • τ)) _ hf
    (w793881 g τ)
  obtain ⟨ℓ, hℓ, h⟩ := w885442 p g v τ
  rw [w102959, w102959, w269974, h]
  exact congrArg _ (PeriodPair.weierstrassP_add_coe _ _ ⟨ℓ, hℓ⟩)

theorem w392639 (g : SL(2, ℤ)) (τ : ℍ) :
    w235363 (g • τ) = w071800 g τ ^ 4 * w235363 τ ∧
      w325411 (g • τ) = w071800 g τ ^ 6 * w325411 τ ∧
      w062041 (g • τ) = w071800 g τ ^ 12 * w062041 τ := by
  obtain ⟨-, hf⟩ := w292934 g τ
  obtain ⟨-, h₂, h₃⟩ := w780898 (w177084 τ) (w177084 (g • τ)) _ hf
    (w793881 g τ)
  have h₄ : w235363 (g • τ) = w071800 g τ ^ 4 * w235363 τ := by
    rw [w235363, w235363, h₂]; ring
  have h₆ : w325411 (g • τ) = w071800 g τ ^ 6 * w325411 τ := by
    rw [w325411, w325411, h₃]; ring
  refine ⟨h₄, h₆, ?_⟩
  rw [w062041, w062041, h₄, h₆]
  ring

theorem w460028 : w842261 := by
  intro p _ g v τ
  exact w556463 p g v τ

theorem w445416 : w341627 := by
  intro k p _ g v τ
  obtain ⟨-, hf⟩ := w292934 g τ
  obtain ⟨h₄, h₆, hΔ⟩ := w392639 g τ
  have w181311 : w071800 g τ ^ 12 ≠ 0 := pow_ne_zero 12 hf
  fin_cases k <;> simp only [w709496]
  · rw [w556463, h₄, h₆, hΔ]
    generalize w071800 g τ = f at w181311 ⊢
    rw [show f ^ 4 * w235363 τ * (f ^ 6 * w325411 τ) * (f ^ 2 * w102959 p v τ) =
        f ^ 12 * (w235363 τ * w325411 τ * w102959 p v τ) by ring, mul_div_mul_left _ _ w181311]
  · rw [w556463, h₄, hΔ]
    generalize w071800 g τ = f at w181311 ⊢
    rw [show (f ^ 4 * w235363 τ) ^ 2 * (f ^ 2 * w102959 p v τ) ^ 2 =
        f ^ 12 * (w235363 τ ^ 2 * w102959 p v τ ^ 2) by ring, mul_div_mul_left _ _ w181311]
  · rw [w556463, h₆, hΔ]
    generalize w071800 g τ = f at w181311 ⊢
    rw [show f ^ 6 * w325411 τ * (f ^ 2 * w102959 p v τ) ^ 3 =
        f ^ 12 * (w325411 τ * w102959 p v τ ^ 3) by ring, mul_div_mul_left _ _ w181311]

end w387988.v752461
