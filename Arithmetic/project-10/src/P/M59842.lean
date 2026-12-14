module
public import P.M15497

@[expose] public section

namespace w387988

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma w185437 (N : ℕ) :
    (1 : ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  simp

private lemma w088499 {N : ℕ} (f : CuspForm (Gamma0 N) 2) (a : ℕ → ℤ)
    (hf : w669086 f a) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (a m : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ m) (f τ) := by
  have h1 := w185437 N
  have : Fact (IsCusp OnePoint.infty (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  have hf' : ∀ n : ℕ, (qExpansion 1 f).coeff n = (a n : ℂ) := hf
  simpa [hf'] using ModularForm.hasSum_qExpansion f one_pos h1 τ

private lemma w908974 {M N : ℕ} (f : CuspForm (Gamma0 M) 2)
    (g : CuspForm (Gamma0 N) 2) (a : ℕ → ℤ) (hf : w669086 f a) (hg : w669086 g a) (τ : ℍ) :
    f τ = g τ :=
  (w088499 f a hf τ).unique (w088499 g a hg τ)

private lemma w183000 (N : ℕ) : w851535 N ∈ Gamma0 N := by
  rw [Gamma0_mem]
  simp [w851535]

private lemma w099080 {M p : ℕ} (hM : 1 ≤ M) (w729626 : p ∣ M)
    (f : CuspForm (Gamma0 M) 2) (hfr : w917580 f)
    (hinv : ∀ τ : ℍ, f (w851535 (M / p) • τ) =
      denom (w851535 (M / p)) τ ^ (2 : ℤ) * f τ) (τ : ℍ) :
    f ((-(1 / p : ℝ)) +ᵥ τ) = f τ := by
  obtain ⟨w, hw⟩ := hfr
  set c := M / p with hc
  have w967547 : (M : ℂ) = p * c := by
    rw [hc]; exact_mod_cast (Nat.mul_div_cancel' w729626).symm
  have hp0 : (p : ℂ) ≠ 0 := by
    rintro h
    have : p = 0 := by exact_mod_cast h
    subst this
    simp at w729626
    omega
  have w646646 : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hz : (τ : ℂ) ≠ 0 := τ.ne_zero
  have w229801 : 0 < ((M : ℂ) * τ).im := by
    simpa using mul_pos (by exact_mod_cast (by omega : 0 < M)) τ.im_pos
  have hu : 0 < (-((M : ℂ) * τ))⁻¹.im := by
    rw [Complex.inv_im, Complex.neg_im, neg_neg]
    exact div_pos w229801 (Complex.normSq_pos.mpr (neg_ne_zero.mpr (by
      intro h; rw [h] at w229801; simp at w229801)))
  set u : ℍ := UpperHalfPlane.mk _ hu
  have w790555 : (u : ℂ) = (-((M : ℂ) * τ))⁻¹ := rfl
  have hden : denom (w851535 c) u = c * u + 1 := by
    have h1 : (w851535 c : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = c := by simp [w851535]
    have h2 : (w851535 c : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by simp [w851535]
    simp [denom, h1, h2]
  have w671926 : (c : ℂ) * u + 1 ≠ 0 := hden ▸ denom_ne_zero _ u
  have w891441 : ((w851535 c • u : ℍ) : ℂ) = u / (c * u + 1) := by
    rw [coe_specialLinearGroup_apply]
    simp [w851535]
  set v : ℍ := (-(1 / p : ℝ)) +ᵥ τ with w826706
  have w636390 : (v : ℂ) = τ - 1 / p := by
    rw [w826706, coe_vadd]; push_cast; ring
  have w961853 : (v : ℂ) ≠ 0 := v.ne_zero
  have w279884 : ((c : ℂ) * u + 1) * τ = v := by
    rw [w636390, w790555]
    field_simp
    rw [w967547]
    field_simp
    ring
  have w459039 : f u = (w : ℤ) * M * (τ : ℂ) ^ 2 * f τ := hw τ u (by
    rw [w790555]; field_simp)
  have w367924 : f (w851535 c • u) = (w : ℤ) * M * (v : ℂ) ^ 2 * f v := hw v _ (by
    rw [w891441, ← w279884]
    calc (M : ℂ) * (((c : ℂ) * u + 1) * τ) * (u / ((c : ℂ) * u + 1)) = M * τ * u := by
          field_simp
      _ = -1 := by rw [w790555]; field_simp)
  have S : f (w851535 c • u) = ((c : ℂ) * u + 1) ^ 2 * f u := by
    rw [hinv u, hden]; norm_cast
  have hw0 : ((w : ℤ) : ℂ) ≠ 0 := by exact_mod_cast w.ne_zero
  have key : ((w : ℤ) * M * (v : ℂ) ^ 2) * f v = ((w : ℤ) * M * (v : ℂ) ^ 2) * f τ := by
    rw [← w367924, S, w459039, ← w279884]; ring
  exact mul_left_cancel₀ (by simp [hw0, w646646, w961853]) key

theorem w193681 : w900583 := by
  intro M f a hM w741467 w350689 hfr
  refine ⟨hM, ⟨f, w741467⟩, fun p hp w729626 ⟨g, hga⟩ ↦ ?_⟩
  have hinv : ∀ τ : ℍ, f (w851535 (M / p) • τ) =
      denom (w851535 (M / p)) τ ^ (2 : ℤ) * f τ := fun τ ↦ by
    rw [w908974 f g a w741467 hga, w908974 f g a w741467 hga]
    exact SlashInvariantForm.slash_action_eqn_SL'' g (w183000 _) τ
  have hper : ∀ τ : ℍ, f ((1 / p : ℝ) +ᵥ τ) = f τ := fun τ ↦ by
    have := w099080 hM w729626 f hfr hinv ((1 / p : ℝ) +ᵥ τ)
    rw [vadd_vadd, neg_add_cancel, zero_vadd] at this
    exact this.symm
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p) with hζ
  have hq : ∀ τ : ℍ, Function.Periodic.qParam 1 ((((1 / p : ℝ) +ᵥ τ : ℍ)) : ℂ) =
      ζ * Function.Periodic.qParam 1 (τ : ℂ) := fun τ ↦ by
    rw [coe_vadd, hζ, Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hsum : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ ((a m : ℂ) * ζ ^ m) •
      Function.Periodic.qParam 1 (τ : ℂ) ^ m) (f τ) := fun τ ↦ by
    have := w088499 f a w741467 ((1 / p : ℝ) +ᵥ τ)
    rw [hper, hq] at this
    convert this using 2 with m
    rw [smul_eq_mul, mul_pow]
    ring
  have h1 := ModularFormClass.qExpansion_coeff_unique one_pos
    (w185437 M) hsum 1
  rw [w741467 1, pow_one] at h1
  have hζ1 : ζ = 1 := by
    have ha : (a 1 : ℂ) ≠ 0 := by exact_mod_cast w350689
    exact mul_left_cancel₀ ha (h1.trans (mul_one _).symm)
  exact (Complex.isPrimitiveRoot_exp p hp.ne_zero).ne_one hp.one_lt hζ1

end w387988
