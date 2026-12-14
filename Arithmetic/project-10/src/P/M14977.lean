module
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

namespace w387988

open Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma w198222 {p : ℕ} (hp : p ≠ 0) (f : ℍ → ℂ) (j : ℕ) (g : GL (Fin 2) ℝ)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ) = !![1, (j : ℝ); 0, (p : ℝ)]) (τ : ℍ) :
    (f ∣[(2 : ℤ)] g) τ = f (g • τ) / p ∧ ((g • τ : ℍ) : ℂ) = (τ + j) / p := by
  have w557112 : g.det.val = p := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hg, Matrix.det_fin_two_of]; ring
  have hpos : 0 < g.det.val := by rw [w557112]; exact_mod_cast Nat.pos_of_ne_zero hp
  have hden : denom g τ = p := by simp [denom, hg]
  have hnum : num g τ = τ + j := by simp [num, hg]
  have hσ : σ g = .refl ℝ ℂ := by rw [σ, ite_eq_left hpos]
  have w357838 : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  refine ⟨?_, by rw [coe_smul_of_det_pos hpos, hnum, hden]⟩
  rw [ModularForm.slash_apply, hσ, w557112, hden]
  simp only [ContinuousAlgEquiv.refl_apply]
  rw [abs_of_nonneg (Nat.cast_nonneg p)]
  norm_num
  field_simp

private lemma w341337 {p : ℕ} (hp : p ≠ 0) (n : ℕ) :
    ∑ j ∈ Finset.range p, (Complex.exp (2 * π * Complex.I / p) ^ n) ^ j =
      if p ∣ n then (p : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp p hp
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd n).2 h]; simp
  · have w713276 : Complex.exp (2 * π * Complex.I / p) ^ n - 1 ≠ 0 :=
      sub_ne_zero.2 fun h1 ↦ h ((hζ.pow_eq_one_iff_dvd n).1 h1)
    have w969259 := geom_sum_mul (Complex.exp (2 * π * Complex.I / p) ^ n) p
    rw [← pow_mul, mul_comm n p, pow_mul, hζ.pow_eq_one, one_pow, sub_self] at w969259
    exact (mul_eq_zero.1 w969259).resolve_right w713276

theorem w222294 {p : ℕ} (hp : p ≠ 0) {f : ℍ → ℂ} {c : ℕ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ c n * Function.Periodic.qParam 1 τ ^ n) (f τ))
    (A : ℕ → GL (Fin 2) ℝ)
    (hA : ∀ j, (A j : Matrix (Fin 2) (Fin 2) ℝ) = !![1, (j : ℝ); 0, (p : ℝ)]) (τ : ℍ) :
    HasSum (fun n : ℕ ↦ c (p * n) * Function.Periodic.qParam 1 τ ^ n)
      (∑ j ∈ Finset.range p, (f ∣[(2 : ℤ)] A j) τ) := by
  classical
  set w : ℂ := Complex.exp (2 * π * Complex.I * τ / p) with hw
  set ζ : ℂ := Complex.exp (2 * π * Complex.I / p) with w629573
  have w357838 : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  have hj : ∀ j ∈ Finset.range p, HasSum (fun n : ℕ ↦ c n * (w * ζ ^ j) ^ n / p)
      ((f ∣[(2 : ℤ)] A j) τ) := by
    intro j _
    obtain ⟨h1, h2⟩ := w198222 hp f j (A j) (hA j) τ
    rw [h1]
    have hq : Function.Periodic.qParam 1 ((A j • τ : ℍ) : ℂ) = w * ζ ^ j := by
      rw [h2, Function.Periodic.qParam, hw, w629573, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      field_simp
    simpa [hq] using (hf (A j • τ)).div_const (p : ℂ)
  have hsum := hasSum_sum hj
  have hinner : ∀ n : ℕ, ∑ j ∈ Finset.range p, c n * (w * ζ ^ j) ^ n / p =
      if p ∣ n then c n * w ^ n else 0 := by
    intro n
    have e : ∀ j, c n * (w * ζ ^ j) ^ n / p = c n * w ^ n / p * (ζ ^ n) ^ j := by
      intro j; ring
    simp_rw [e]
    rw [← Finset.mul_sum, w341337 hp n]
    split_ifs
    · field_simp
    · simp
  simp_rw [hinner] at hsum
  have hinj : Function.Injective (fun m : ℕ ↦ p * m) := fun a b h ↦
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp) h
  rw [← hinj.hasSum_iff] at hsum
  · convert hsum using 2 with m
    simp only [Function.comp_apply, dvd_mul_right, ite_true]
    congr 1
    rw [pow_mul, hw, ← Complex.exp_nat_mul, Function.Periodic.qParam]
    congr 2
    field_simp
    simp
  · rintro n hn
    rw [ite_eq_right_iff]
    rintro ⟨m, rfl⟩
    exact absurd ⟨m, rfl⟩ hn

end w387988
