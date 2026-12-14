module
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.Cusps

@[expose] public section

namespace w387988

open Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

theorem w229622 {M p : ℕ} (hp : p.Prime) (f : CuspForm (Gamma0 M) 2)
    (s : ℤ) (hs : ¬ (p : ℤ) ∣ s) (hf : ∀ τ : ℍ, f (((s : ℝ) / p) +ᵥ τ) = f τ) :
    (qExpansion 1 f).coeff 1 = 0 := by
  have hΓ : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    simp [strictPeriods_Gamma0]
  have : Fact (IsCusp OnePoint.infty (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos hΓ⟩
  set ζ : ℂ := Complex.exp (2 * π * Complex.I * ((s : ℂ) / p)) with hζ
  have hq : ∀ τ : ℍ, Function.Periodic.qParam 1 (((s : ℝ) / p) +ᵥ τ : ℍ) =
      ζ * Function.Periodic.qParam 1 τ := fun τ ↦ by
    simp only [Function.Periodic.qParam, UpperHalfPlane.coe_vadd, hζ, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hsum : ∀ τ : ℍ, HasSum (fun m ↦ ((qExpansion 1 f).coeff m * ζ ^ m) •
      Function.Periodic.qParam 1 τ ^ m) (f τ) := fun τ ↦ by
    have h := ModularForm.hasSum_qExpansion (f := f) one_pos hΓ (((s : ℝ) / p) +ᵥ τ)
    rw [hf τ, hq τ] at h
    convert h using 2 with m
    rw [smul_eq_mul, mul_pow]
    ring
  have h₁ := ModularFormClass.qExpansion_coeff_unique one_pos hΓ hsum 1
  have hζ₁ : ζ ≠ 1 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
    have hp₀ : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hsn : (s : ℂ) = p * n := by
      field_simp at hn
      linear_combination hn
    exact hs ⟨n, by exact_mod_cast hsn⟩
  rw [pow_one] at h₁
  have h₂ : (qExpansion 1 f).coeff 1 * (ζ - 1) = 0 := by linear_combination h₁
  exact (mul_eq_zero.mp h₂).resolve_right (sub_ne_zero.mpr hζ₁)

end w387988
