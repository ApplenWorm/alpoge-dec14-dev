module
public import P.M51505
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

@[expose] public section

namespace w439130.v262029.v131027

open UpperHalfPlane ModularForm MvPolynomial
open scoped MatrixGroups

namespace w604972

noncomputable def w475886 (a b : ℕ) : ModularForm 𝒮ℒ ((4 * a + 6 * b : ℕ) : ℤ) :=
  ModularForm.mcast (by push_cast; ring) ((E₄.pow a).mul (E₆.pow b))

theorem w640244 (a b : ℕ) (τ : ℍ) : w475886 a b τ = E₄ τ ^ a * E₆ τ ^ b := by
  simp [w475886, mcast_apply]

theorem w253932 (a b : ℕ) : (qExpansion 1 (w475886 a b)).coeff 0 = 1 := by
  have h4 : (qExpansion 1 E₄).coeff 0 = 1 := EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩
  have w911673 : (qExpansion 1 E₆).coeff 0 = 1 := EisensteinSeries.E_qExpansion_coeff_zero _ ⟨3, rfl⟩
  rw [w475886, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow] at h4 w911673 ⊢
  simp [h4, w911673]

theorem v532235 (a b : ℕ) :
    (X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) ℂ).IsWeightedHomogeneous ![4, 6] (4 * a + 6 * b) := by
  have hp : ∀ (i : Fin 2) (n : ℕ),
      (X i ^ n : MvPolynomial (Fin 2) ℂ).IsWeightedHomogeneous ![4, 6] (n * ![4, 6] i) := by
    intro i n
    induction n with
    | zero => simpa using isWeightedHomogeneous_one ℂ ![4, 6]
    | succ n ih =>
      rw [pow_succ, Nat.succ_mul]
      exact ih.mul (isWeightedHomogeneous_X ℂ ![4, 6] i)
  have h := (hp 0 a).mul (hp 1 b)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  convert h using 1
  ring

theorem w390067 {Q : MvPolynomial (Fin 2) ℂ} {n : ℕ}
    (hQ : Q.IsWeightedHomogeneous ![4, 6] n) :
    (C (1 / 1728) * (X 0 ^ 3 - X 1 ^ 2) * Q).IsWeightedHomogeneous ![4, 6] (12 + n) := by
  have h3 := v532235 (a := 3) (b := 0)
  have h2 := v532235 (a := 0) (b := 2)
  simp only [pow_zero, mul_one, one_mul] at h3 h2
  have hD : (C (1 / 1728) * (X 0 ^ 3 - X 1 ^ 2) : MvPolynomial (Fin 2) ℂ).IsWeightedHomogeneous
      ![4, 6] 12 := by
    have hsub : (X 0 ^ 3 - X 1 ^ 2 : MvPolynomial (Fin 2) ℂ).IsWeightedHomogeneous ![4, 6] 12 := by
      rw [← mem_weightedHomogeneousSubmodule] at h3 h2 ⊢
      exact Submodule.sub_mem _ h3 h2
    simpa using (isWeightedHomogeneous_C ![4, 6] (1 / 1728 : ℂ)).mul hsub
  exact hD.mul hQ

theorem w176930 (w : ℕ) (f : ModularForm 𝒮ℒ w) :
    ∃ P : MvPolynomial (Fin 2) ℂ, P.IsWeightedHomogeneous ![4, 6] w ∧
      ∀ τ, f τ = eval ![E₄ τ, E₆ τ] P := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  rcases Nat.even_or_odd w with w000881 | hodd
  swap
  · have hf : f = 0 := levelOne_odd_weight_eq_zero ((Int.odd_coe_nat w).mpr hodd) f
    exact ⟨0, isWeightedHomogeneous_zero ℂ _ _, fun τ => by simp [hf]⟩
  by_cases h0 : w = 0
  · subst h0
    obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const f
    exact ⟨C c, isWeightedHomogeneous_C _ _, fun τ => by simp [hc]⟩
  by_cases h2 : w = 2
  · subst h2
    have hf : f = 0 := rank_zero_iff_forall_zero.mp levelOne_weight_two_rank_zero f
    exact ⟨0, isWeightedHomogeneous_zero ℂ _ _, fun τ => by simp [hf]⟩
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℕ, 4 * a + 6 * b = w := by
    have := Nat.even_iff.mp w000881
    by_cases h4 : w % 4 = 0
    · exact ⟨w / 4, 0, by omega⟩
    · exact ⟨(w - 6) / 4, 1, by omega⟩
  obtain ⟨g, hg⟩ := sub_smul_isCuspForm f (w475886 a b) (w253932 a b)
  set c := (qExpansion 1 f).coeff 0
  have w741465 : ∀ τ, g τ = f τ - c * (E₄ τ ^ a * E₆ τ ^ b) := fun τ => by
    rw [← w640244]
    exact congrArg (fun F : ModularForm 𝒮ℒ _ => F τ) hg
  set q := CuspForm.discriminantEquiv g
  have hfτ : ∀ τ, f τ = c * (E₄ τ ^ a * E₆ τ ^ b) + (E₄ τ ^ 3 - E₆ τ ^ 2) / 1728 * q τ := fun τ => by
    rw [← discriminant_eq_E₄_cube_sub_E₆_sq, discriminant_mul_discriminantEquiv_apply, w741465]
    ring
  have hm := (isWeightedHomogeneous_C ![4, 6] c).mul (v532235 a b)
  rw [zero_add] at hm
  by_cases h12 : 12 ≤ 4 * a + 6 * b
  · obtain ⟨Q, hQ, w071167⟩ := ih (4 * a + 6 * b - 12) (by omega)
      (ModularForm.mcast (by push_cast; omega) q)
    refine ⟨C c * (X 0 ^ a * X 1 ^ b) + C (1 / 1728) * (X 0 ^ 3 - X 1 ^ 2) * Q, ?_, fun τ => ?_⟩
    · have hD := w390067 hQ
      rw [show 12 + (4 * a + 6 * b - 12) = 4 * a + 6 * b by omega] at hD
      exact hm.add hD
    · rw [hfτ τ, show q τ = _ from w071167 τ]
      simp only [map_add, map_mul, map_sub, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
  · have hq : ⇑q = 0 := ModularFormClass.levelOne_neg_weight_eq_zero
      (show ((4 * a + 6 * b : ℕ) : ℤ) - 12 < 0 by push_cast; omega) q
    refine ⟨C c * (X 0 ^ a * X 1 ^ b), hm, fun τ => ?_⟩
    rw [hfτ τ, hq]
    simp

end w604972

theorem w232368 : w604972 := w604972.w176930

end w439130.v262029.v131027
