module
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Data.Nat.Prime.Int

@[expose] public section

namespace w387988

open Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma w147472 (A : SL(2, ℤ)) (i j : Fin 2) :
    ((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j =
      ((A : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) :=
  rfl

theorem w188047 {k : ℤ} {M p : ℕ} (hp : p.Prime) (w729626 : ¬ p ∣ M) {f : ℍ → ℂ}
    {D : GL (Fin 2) ℝ} (hD : (D : Matrix (Fin 2) (Fin 2) ℝ) = !![(p : ℝ), 0; 0, 1])
    (hf : ∀ γ ∈ Gamma0 M, f ∣[k] γ = f) (hg : ∀ γ ∈ Gamma0 M, (f ∣[k] D) ∣[k] γ = f ∣[k] D) :
    ∃ s : ℤ, ¬ (p : ℤ) ∣ s ∧ ∀ τ : ℍ, f (((s : ℝ) / p) +ᵥ τ) = f τ := by
  have hp₀ : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, a * (p : ℤ) ^ 2 - b * M = 1 := by
    have hcop : Nat.Coprime (p ^ 2) M :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr w729626)
    refine ⟨Nat.gcdA (p ^ 2) M, -Nat.gcdB (p ^ 2) M, ?_⟩
    have h := Nat.gcd_eq_gcd_ab (p ^ 2) M
    rw [hcop.gcd_eq_one] at h
    push_cast at h
    linear_combination -h
  have hab' : (a : ℝ) * (p : ℝ) ^ 2 - b * M = 1 := by exact_mod_cast hab
  have ha : (a : ℝ) = (1 + b * M) / (p : ℝ) ^ 2 := by
    field_simp
    linear_combination hab'
  let U : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; (M : ℝ) / p, 1]
    (by simp [Matrix.det_fin_two_of])
  have w262958 : (U : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; (M : ℝ) / p, 1] := rfl
  let L : SL(2, ℤ) := ⟨!![1, 0; (M : ℤ), 1], by simp [Matrix.det_fin_two_of]⟩
  have hL : L ∈ Gamma0 M := Gamma0_mem.mpr (by simp [L])
  have w953646 : U * D = D * (L : GL (Fin 2) ℝ) := by
    ext i j
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, w147472, w262958, hD]
    fin_cases i <;> fin_cases j <;> simp [L, hp₀]
  have hU : f ∣[k] U = f := by
    have h₁ : (f ∣[k] U) ∣[k] D = f ∣[k] D := by
      rw [← SlashAction.slash_mul, w953646, SlashAction.slash_mul, ← ModularForm.SL_slash, hg L hL]
    calc f ∣[k] U = ((f ∣[k] U) ∣[k] D) ∣[k] D⁻¹ := by
          rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
      _ = f := by rw [h₁, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
  let γ : SL(2, ℤ) := ⟨!![a, b; (M : ℤ), (p : ℤ) ^ 2], by
    rw [Matrix.det_fin_two_of]; linear_combination hab⟩
  let γ' : SL(2, ℤ) := ⟨!![(p : ℤ) ^ 2, -b; -(M : ℤ), a], by
    rw [Matrix.det_fin_two_of]; linear_combination hab⟩
  have hγ : γ ∈ Gamma0 M := Gamma0_mem.mpr (by simp [γ])
  have hγ' : γ' ∈ Gamma0 M := Gamma0_mem.mpr (by simp [γ'])
  set s : ℤ := b ^ 2 * M with hs
  let δ : SL(2, ℤ) :=
    ⟨!![1 + b * M * p, b * M * s; M * (p : ℤ) ^ 3, M * (p : ℤ) ^ 2 * s + 1 - b * M * p],
      by rw [Matrix.det_fin_two_of, hs]; ring⟩
  have hδ : δ ∈ Gamma0 M := Gamma0_mem.mpr (by simp [δ])
  let T : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.upperRightHom ((s : ℝ) / p)
  have hTm : (T : Matrix (Fin 2) (Fin 2) ℝ) = !![1, (s : ℝ) / p; 0, 1] := rfl
  have hmul : (γ : GL (Fin 2) ℝ) * U * (γ' : GL (Fin 2) ℝ) * T = (δ : GL (Fin 2) ℝ) := by
    ext i j
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, w147472, w262958, hTm]
    fin_cases i <;> fin_cases j <;> simp [γ, γ', δ, hs, ha] <;> field_simp <;> ring
  have w862524 : ∀ A ∈ Gamma0 M, f ∣[k] (A : GL (Fin 2) ℝ) = f := fun A hA ↦ hf A hA
  have hT : f ∣[k] T = f := by
    have hY : f ∣[k] ((γ : GL (Fin 2) ℝ) * U * (γ' : GL (Fin 2) ℝ)) = f := by
      rw [SlashAction.slash_mul, SlashAction.slash_mul, w862524 γ hγ, hU, w862524 γ' hγ']
    calc f ∣[k] T = (f ∣[k] ((γ : GL (Fin 2) ℝ) * U * (γ' : GL (Fin 2) ℝ))) ∣[k] T := by rw [hY]
      _ = f := by rw [← SlashAction.slash_mul, hmul, w862524 δ hδ]
  have w903077 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpb : ¬ (p : ℤ) ∣ b := fun h ↦ w903077.not_dvd_one (by
    rw [← hab]; exact dvd_sub (dvd_mul_of_dvd_right (dvd_pow_self _ two_ne_zero) _)
      (dvd_mul_of_dvd_left h _))
  have w625033 : ¬ (p : ℤ) ∣ M := by exact_mod_cast w729626
  refine ⟨s, fun h ↦ ?_, fun τ ↦ ?_⟩
  · rcases w903077.dvd_or_dvd h with h | h
    · exact hpb (w903077.dvd_of_dvd_pow h)
    · exact w625033 h
  ·
    rw [← congr_fun hT τ]
    have w239453 : T • τ = ((s : ℝ) / p) +ᵥ τ := by
      ext
      simp [T, σ, num, denom, coe_vadd, UpperHalfPlane.coe_smul, add_comm]
    simp_rw [ModularForm.slash_def, w239453]
    simp [T, σ, denom, Matrix.GeneralLinearGroup.val_det_apply]

end w387988
