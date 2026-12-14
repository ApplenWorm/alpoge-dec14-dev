module

public import P.M45615
public import Mathlib.NumberTheory.ModularForms.SlashActions

@[expose] public section

open UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace w243448

private lemma w141326 {m : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ w579006 m) :
    x.1 * x.2.2 = m ∧ m ≠ 0 ∧ x.2.1 < x.2.2 := by
  obtain ⟨ad, w437290, hx⟩ := Finset.mem_biUnion.1 hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨h₁, h₂⟩ := Nat.mem_divisorsAntidiagonal.1 w437290
  exact ⟨h₁, h₂, Finset.mem_range.1 hb⟩

private lemma w904892 {m : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ w579006 m) :
    (x.1 : ℤ) * x.2.2 = m ∧ 0 < (x.1 : ℤ) ∧ 0 < (x.2.2 : ℤ) ∧ 0 ≤ (x.2.1 : ℤ) ∧
      (x.2.1 : ℤ) < x.2.2 := by
  obtain ⟨hm, hm0, hb⟩ := w141326 hx
  have ha : 0 < x.1 := Nat.pos_of_ne_zero fun h ↦ hm0 (by rw [← hm, h, zero_mul])
  have hd : 0 < x.2.2 := by omega
  refine ⟨by exact_mod_cast hm, by exact_mod_cast ha, by exact_mod_cast hd, by positivity,
    by exact_mod_cast hb⟩

private lemma w061600 {m : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ w579006 m) (τ : ℍ) :
    (w476284 x τ : ℂ) = ((x.1 : ℂ) * τ + x.2.1) / x.2.2 := by
  obtain ⟨-, ha, hd, -, -⟩ := w904892 hx
  have ha' : (0 : ℝ) < x.1 := by exact_mod_cast ha
  have hd' : (0 : ℝ) < x.2.2 := by exact_mod_cast hd
  have w588651 : 0 < (((x.1 : ℂ) * τ + x.2.1) / x.2.2).im := by
    have : (((x.1 : ℂ) * τ + x.2.1) / x.2.2).im = x.1 * τ.im / x.2.2 := by
      simp [Complex.div_natCast_im]
    rw [this]
    have := τ.im_pos
    positivity
  rw [w476284, ofComplex_apply_of_im_pos w588651]

private lemma w793927 (ε : SL(2, ℤ)) (z : ℍ) :
    ((ε 1 0 : ℤ) : ℂ) * z + (ε 1 1 : ℤ) ≠ 0 := by
  intro h0
  have w588651 := congrArg Complex.im h0
  have w795422 := congrArg Complex.re h0
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, add_zero, Complex.zero_im, Complex.add_re, Complex.mul_re, Complex.zero_re,
    sub_zero, UpperHalfPlane.coe_im, UpperHalfPlane.coe_re] at w588651 w795422
  have hr : ε 1 0 = 0 := by
    rcases mul_eq_zero.1 w588651 with h | h
    · exact_mod_cast h
    · exact absurd h z.im_ne_zero
  have hs : ε 1 1 = 0 := by
    rw [hr, Int.cast_zero, zero_mul, zero_add] at w795422
    exact_mod_cast w795422
  have w557112 := ε.det_coe
  rw [Matrix.det_fin_two, hr, hs] at w557112
  simp at w557112

private lemma w122216 {c₂ c₁ c₀ : ℤ}
    (h₁ : (c₂ : ℂ) * Complex.I ^ 2 + c₁ * Complex.I + c₀ = 0)
    (h₂ : (c₂ : ℂ) * (2 * Complex.I) ^ 2 + c₁ * (2 * Complex.I) + c₀ = 0) :
    c₂ = 0 ∧ c₁ = 0 ∧ c₀ = 0 := by
  have e₁ := congrArg Complex.re h₁
  have f₁ := congrArg Complex.im h₁
  have e₂ := congrArg Complex.re h₂
  have hc₁ : c₁ = 0 := by simpa [mul_pow] using f₁
  simp [mul_pow] at e₁ e₂
  norm_num at e₂
  have hc₂ : (c₂ : ℝ) = 0 := by linarith
  have hc₀ : (c₀ : ℝ) = 0 := by linarith
  exact ⟨by exact_mod_cast hc₂, hc₁, by exact_mod_cast hc₀⟩

private lemma w813839 {m : ℕ} {x y : ℕ × ℕ × ℕ} (hx : x ∈ w579006 m)
    (hy : y ∈ w579006 m) (ε : SL(2, ℤ)) (τ : ℍ)
    (h : w476284 x τ = ε • w476284 y τ) :
    ((x.1 : ℂ) * τ + x.2.1) * ((ε 1 0 : ℂ) * ((y.1 : ℂ) * τ + y.2.1) + (ε 1 1 : ℂ) * y.2.2) =
      x.2.2 * ((ε 0 0 : ℂ) * ((y.1 : ℂ) * τ + y.2.1) + (ε 0 1 : ℂ) * y.2.2) := by
  have hτ := congrArg (fun z : ℍ ↦ (z : ℂ)) h
  have hden := w793927 ε (w476284 y τ)
  simp only [coe_specialLinearGroup_apply, algebraMap_int_eq, eq_intCast,
    Complex.ofReal_intCast] at hτ
  obtain ⟨-, -, hd, -, -⟩ := w904892 hx
  obtain ⟨-, -, hd', -, -⟩ := w904892 hy
  have w385885 : (x.2.2 : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have w835829 : (y.2.2 : ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
  rw [w061600 hx, div_eq_div_iff w385885 hden, w061600 hy] at hτ
  field_simp at hτ
  linear_combination hτ

private lemma w268601 {m : ℕ} {x y : ℕ × ℕ × ℕ} (hx : x ∈ w579006 m)
    (hy : y ∈ w579006 m) (ε : SL(2, ℤ))
    (h : ∀ τ : ℍ, w476284 x τ = ε • w476284 y τ) : x = y := by
  obtain ⟨hm, ha, hd, hb, w700477⟩ := w904892 hx
  obtain ⟨hm', ha', hd', hb', hbd'⟩ := w904892 hy
  have key : ∀ τ : ℍ, (((x.1 : ℤ) * ε 1 0 * y.1 : ℤ) : ℂ) * (τ : ℂ) ^ 2 +
      (((x.1 : ℤ) * (ε 1 0 * y.2.1 + ε 1 1 * y.2.2) + x.2.1 * ε 1 0 * y.1 -
        x.2.2 * ε 0 0 * y.1 : ℤ) : ℂ) * τ +
      (((x.2.1 : ℤ) * (ε 1 0 * y.2.1 + ε 1 1 * y.2.2) -
        x.2.2 * (ε 0 0 * y.2.1 + ε 0 1 * y.2.2) : ℤ) : ℂ) = 0 := fun τ ↦ by
    have hc := w813839 hx hy ε τ (h τ)
    push_cast
    linear_combination hc
  have k₂ := key (UpperHalfPlane.mk (2 * Complex.I) (by simp))
  rw [UpperHalfPlane.coe_mk] at k₂
  obtain ⟨c₂, c₁, c₀⟩ := w122216 (key UpperHalfPlane.I) k₂
  have hr : ε 1 0 = 0 := by
    rcases mul_eq_zero.1 c₂ with h' | h'
    · rcases mul_eq_zero.1 h' with h'' | h''
      · omega
      · exact h''
    · omega
  have w557112 := ε.det_coe
  rw [Matrix.det_fin_two, hr, mul_zero, sub_zero] at w557112
  rw [hr] at c₁ c₀
  have hAD : (x.1 : ℤ) * y.2.2 = x.2.2 * y.1 ∧
      (x.2.1 : ℤ) * y.2.2 - x.2.2 * y.2.1 = ε 1 1 * (x.2.2 * ε 0 1 * y.2.2) := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' w557112 with ⟨hp, hs⟩ | ⟨hp, hs⟩ <;>
      rw [hp, hs] at c₁ c₀ <;> rw [hs]
    · exact ⟨by linear_combination c₁, by linear_combination c₀⟩
    · exact ⟨by linear_combination -c₁, by linear_combination -c₀⟩
  have hA : (x.1 : ℤ) = y.1 := by
    have h0 : (y.2.2 : ℤ) * ((x.1 - y.1) * (x.1 + y.1)) = 0 := by
      linear_combination (x.1 : ℤ) * hAD.1 + (y.1 : ℤ) * hm - (y.1 : ℤ) * hm'
    rcases mul_eq_zero.1 h0 with h' | h'
    · omega
    · rcases mul_eq_zero.1 h' with h'' | h''
      · linarith
      · omega
  have hD : (x.2.2 : ℤ) = y.2.2 := by
    have h0 : (x.1 : ℤ) * (x.2.2 - y.2.2) = 0 := by
      linear_combination hm - hm' - (y.2.2 : ℤ) * hA
    rcases mul_eq_zero.1 h0 with h' | h'
    · omega
    · linarith
  have hB : (x.2.1 : ℤ) = y.2.1 := by
    have hk : (x.2.1 : ℤ) - y.2.1 = ε 1 1 * ε 0 1 * x.2.2 := by
      refine mul_left_cancel₀ hd.ne' ?_
      linear_combination hAD.2 + ((x.2.1 : ℤ) - ε 1 1 * ε 0 1 * x.2.2) * hD
    have hk₁ : ε 1 1 * ε 0 1 < 1 := by
      by_contra hc
      push Not at hc
      nlinarith
    have hk₂ : -1 < ε 1 1 * ε 0 1 := by
      by_contra hc
      push Not at hc
      nlinarith
    have hk₀ : ε 1 1 * ε 0 1 = 0 := by omega
    rw [hk₀, zero_mul] at hk
    linarith
  ext
  · exact_mod_cast hA
  · exact_mod_cast hB
  · exact_mod_cast hD

private lemma w606388 {m : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ w579006 m)
    (γ : SL(2, ℤ)) : ∃ y ∈ w579006 m, ∃ δ : SL(2, ℤ), ∀ τ : ℍ,
      w476284 x (γ • τ) = δ • w476284 y τ := by
  obtain ⟨hm, ha, hd, -, -⟩ := w904892 hx
  set A : Matrix (Fin 2) (Fin 2) ℤ := !![(x.1 : ℤ), x.2.1; 0, x.2.2] * γ with w948971
  have w271926 : A.det = m := by
    rw [w948971, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, Matrix.det_fin_two_of,
      mul_one, mul_zero, sub_zero, hm]
  obtain ⟨δ, y, hy, hδ⟩ := w470507 A (by rw [w271926, ← hm]; positivity)
  rw [w271926, Int.toNat_natCast] at hy
  refine ⟨y, hy, δ, fun τ ↦ UpperHalfPlane.ext ?_⟩
  have hden := w793927 γ τ
  have w385885 : (x.2.2 : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [hδ τ, w061600 hx, coe_specialLinearGroup_apply]
  simp only [w948971, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at hden ⊢
  push_cast
  have w594804 : ((0 : ℂ) * γ 0 0 + x.2.2 * γ 1 0) * τ + (0 * γ 0 1 + x.2.2 * γ 1 1) =
      x.2.2 * (γ 1 0 * τ + γ 1 1) := by ring
  rw [eq_div_iff (by rw [w594804]; exact mul_ne_zero w385885 hden), w594804, ← mul_assoc,
    div_mul_cancel₀ _ w385885, add_mul, mul_assoc, div_mul_cancel₀ _ hden]
  ring

theorem w994974 (m : ℕ) (γ : SL(2, ℤ)) :
    ∃ e : w579006 m ≃ w579006 m, ∀ x : w579006 m, ∃ δ : SL(2, ℤ), ∀ τ : ℍ,
      w476284 x (γ • τ) = δ • w476284 (e x) τ := by
  have hC : ∀ x : w579006 m, ∃ y : w579006 m, ∃ δ : SL(2, ℤ), ∀ τ : ℍ,
      w476284 x (γ • τ) = δ • w476284 y τ := fun x ↦ by
    obtain ⟨y, hy, δ, hδ⟩ := w606388 x.2 γ
    exact ⟨⟨y, hy⟩, δ, hδ⟩
  choose f δ hf using hC
  have hinj : Function.Injective f := by
    intro x₁ x₂ h₁₂
    refine Subtype.ext (w268601 x₁.2 x₂.2 (δ x₁ * (δ x₂)⁻¹) fun σ ↦ ?_)
    have h₁ := hf x₁ (γ⁻¹ • σ)
    have h₂ := hf x₂ (γ⁻¹ • σ)
    rw [smul_inv_smul] at h₁ h₂
    rw [h₁, h₁₂, mul_smul, h₂, inv_smul_smul]
  exact ⟨Equiv.ofBijective f hinj.bijective_of_finite, fun x ↦ ⟨δ x, hf x⟩⟩

end w243448
