module

public import P.M75613
public import Mathlib.NumberTheory.ModularForms.SlashActions

@[expose] public section

open UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace w243448

private lemma w434377 (p q r s : ℤ) (hm : 0 < p * s - q * r) :
    ∃ α β γ' δ a b d : ℤ, α * δ - β * γ' = 1 ∧ 0 < a ∧ 0 < d ∧ 0 ≤ b ∧ b < d ∧
      a * d = p * s - q * r ∧ α * a = p ∧ γ' * a = r ∧ α * b + β * d = q ∧
      γ' * b + δ * d = s := by
  set g : ℤ := (Int.gcd p r : ℤ) with w799495
  have hg : 0 < g := by
    rw [w799495, Nat.cast_pos, Int.gcd_pos_iff]
    by_contra h
    push Not at h
    rw [h.1, h.2] at hm
    simp at hm
  obtain ⟨p', hp⟩ : g ∣ p := Int.gcd_dvd_left p r
  obtain ⟨r', hr⟩ : g ∣ r := Int.gcd_dvd_right p r
  set u := Int.gcdA p r
  set v := Int.gcdB p r
  have w358853 : g = p * u + r * v := Int.gcd_eq_gcd_ab p r
  have h1 : p' * u + r' * v = 1 := by
    refine mul_left_cancel₀ hg.ne' ?_
    linear_combination (-1 : ℤ) * w358853 - u * hp - v * hr
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = p' * s - r' * q := ⟨_, rfl⟩
  have hgd : g * d = p * s - q * r := by linear_combination g * hd - s * hp + q * hr
  have w372449 : 0 < d := by
    by_contra h
    push Not at h
    nlinarith
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℤ, b₀ = u * q + v * s := ⟨_, rfl⟩
  have w157548 : d * (b₀ / d) + b₀ % d = b₀ := Int.mul_ediv_add_emod b₀ d
  refine ⟨p', p' * (b₀ / d) - v, r', r' * (b₀ / d) + u, g, b₀ % d, d, ?_, hg, w372449,
    Int.emod_nonneg _ w372449.ne', Int.emod_lt_of_pos _ w372449, hgd, ?_, ?_, ?_, ?_⟩
  · linear_combination h1
  · linear_combination (-1 : ℤ) * hp
  · linear_combination (-1 : ℤ) * hr
  · linear_combination p' * w157548 + p' * hb₀ - v * hd + q * h1
  · linear_combination r' * w157548 + r' * hb₀ + u * hd + s * h1

theorem w470507 (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : 0 < A.det) :
    ∃ γ : SL(2, ℤ), ∃ x ∈ w579006 A.det.toNat, ∀ τ : ℍ,
      ((γ • w476284 x τ : ℍ) : ℂ) = (A 0 0 * τ + A 0 1) / (A 1 0 * τ + A 1 1) := by
  obtain ⟨α, β, γ', δ, a, b, d, w557112, ha, hd, hb, w700477, w437290, hαa, w721897, w225469, w341837⟩ :=
    w434377 (A 0 0) (A 0 1) (A 1 0) (A 1 1) (by rw [← Matrix.det_fin_two]; exact hA)
  have w271926 : A.det = a * d := by rw [Matrix.det_fin_two]; linarith
  obtain ⟨γ, hγ⟩ : ∃ γ : SL(2, ℤ), (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![α, β; γ', δ] :=
    ⟨⟨_, by rw [Matrix.det_fin_two_of]; exact w557112⟩, rfl⟩
  refine ⟨γ,
    (a.toNat, b.toNat, d.toNat), ?_, fun τ ↦ ?_⟩
  · refine Finset.mem_biUnion.2 ⟨(a.toNat, d.toNat), Nat.mem_divisorsAntidiagonal.2 ⟨?_, ?_⟩,
      Finset.mem_image.2 ⟨b.toNat, Finset.mem_range.2 (by omega), rfl⟩⟩
    · rw [w271926, Int.toNat_mul ha.le hd.le]
    · omega
  have hcast : ∀ n : ℤ, 0 ≤ n → ((n.toNat : ℕ) : ℂ) = (n : ℂ) := fun n hn ↦ by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn]
  have w385885 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have w588651 : 0 < (((a.toNat : ℂ) * τ + b.toNat) / d.toNat).im := by
    rw [hcast a ha.le, hcast b hb, hcast d hd.le]
    have : (((a : ℂ) * τ + b) / d).im = a * τ.im / d := by
      simp [Complex.div_intCast_im]
    rw [this]
    have : (0 : ℝ) < a := by exact_mod_cast ha
    have : (0 : ℝ) < d := by exact_mod_cast hd
    have := τ.im_pos
    positivity
  have hx : (w476284 (a.toNat, b.toNat, d.toNat) τ : ℂ) = ((a : ℂ) * τ + b) / d := by
    rw [w476284, ofComplex_apply_of_im_pos w588651]
    change ((a.toNat : ℂ) * τ + b.toNat) / d.toNat = _
    rw [hcast a ha.le, hcast b hb, hcast d hd.le]
  rw [coe_specialLinearGroup_apply, hx]
  simp only [hγ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  have hnum : (α : ℂ) * (((a : ℂ) * τ + b) / d) + β = ((A 0 0 : ℂ) * τ + A 0 1) / d := by
    rw [← hαa, ← w225469]
    push_cast
    field_simp
    ring
  have hden : (γ' : ℂ) * (((a : ℂ) * τ + b) / d) + δ = ((A 1 0 : ℂ) * τ + A 1 1) / d := by
    rw [← w721897, ← w341837]
    push_cast
    field_simp
    ring
  rw [hnum, hden, div_div_div_cancel_right₀ w385885]

end w243448
