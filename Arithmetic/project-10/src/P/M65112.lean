module

public import P.M64846

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace w357961.w080701.w086414

variable {k : Type} [Field k]

theorem w318774 (f g : k[X]) (c : k) : wronskian f (g - C c * f) = wronskian f g := by
  simp only [wronskian, derivative_sub, derivative_mul, derivative_C]
  ring

theorem w159173 {f g : k[X]} (hW : wronskian f g ≠ 0) :
    (wronskian f g).natDegree + 2 ≤ 2 * w555703 f g := by
  have hlt := natDegree_wronskian_lt_add hW
  have hf := w498229 f g
  have hg := w478139 f g
  by_cases hfg : f.natDegree = g.natDegree
  swap
  · omega
  have w029106 : f ≠ 0 := fun e => hW (by simp [e])
  have hg0 : g ≠ 0 := fun e => hW (by simp [e])
  have hl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 w029106
  set c := g.leadingCoeff / f.leadingCoeff with hc
  have hc0 : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.2 hg0) hl
  rw [← w318774 f g c] at hW ⊢
  have w713276 : g - C c * f ≠ 0 := fun e => hW (by simp [e])
  have w795580 : (g - C c * f).degree < g.degree := by
    refine degree_sub_lt_left ?_ hg0 ?_
    · rw [degree_C_mul hc0, degree_eq_natDegree w029106, degree_eq_natDegree hg0, hfg]
    · rw [leadingCoeff_mul, leadingCoeff_C, hc, div_mul_cancel₀ _ hl]
  have h₁ := natDegree_lt_natDegree w713276 w795580
  have h₂ := natDegree_wronskian_lt_add hW
  omega

theorem w246280 {f g : k[X]} (hW : wronskian f g ≠ 0) (v : OnePoint k) :
    w698702 v (w555703 f g) (w465446 v f g) ≤ w698702 v (2 * w555703 f g - 2) (wronskian f g) + 1 := by
  induction v using OnePoint.rec with
  | infty =>
    have hlt := natDegree_wronskian_lt_add hW
    have hg := w478139 f g
    have hf := w498229 f g
    simp only [w164349, w982457]
    omega
  | coe v =>
    simp only [w430180, w203885]
    set q := g - C v * f with hq
    set o := rootMultiplicity v q
    have h₁ : (X - C v) ^ o ∣ q := pow_rootMultiplicity_dvd q v
    have h₂ : (X - C v) ^ (o - 1) ∣ derivative q := pow_sub_one_dvd_derivative_of_pow_dvd h₁
    have h₃ : (X - C v) ^ (o - 1) ∣ q := (pow_dvd_pow _ (Nat.sub_le o 1)).trans h₁
    have h₄ : (X - C v) ^ (o - 1) ∣ wronskian f g := by
      rw [← w318774 f g v, ← hq]
      exact dvd_sub (h₂.mul_left _) (h₃.mul_left _)
    have := (le_rootMultiplicity_iff hW).2 h₄
    omega

theorem w715205 {f g : k[X]} (hW : wronskian f g ≠ 0) (N : Finset (OnePoint k)) :
    ∑ v ∈ N, w698702 v (w555703 f g) (w465446 v f g) + 2 ≤ 2 * w555703 f g + N.card := by
  have w795580 := w159173 hW
  have h₁ := w423971 hW (D := 2 * w555703 f g - 2) (by omega) N
  have h₂ := Finset.sum_le_sum fun v (_ : v ∈ N) => w246280 hW v
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h₂
  omega

theorem w413018 {f g : k[X]} (hD : w555703 f g = 1) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    (hfix : ∀ v ∈ N, w698702 v 1 (w465446 v f g) ≠ 0) : g = f * X := by
  by_contra w713276
  have hq : g - f * X ≠ 0 := sub_ne_zero.2 w713276
  have hf := w498229 f g
  have hg := w478139 f g
  have w795580 : (g - f * X).natDegree ≤ max g.natDegree (f.natDegree + 1) :=
    (natDegree_sub_le _ _).trans (max_le_max le_rfl (natDegree_mul_le.trans (by simp)))
  have h₁ := w423971 hq (D := 2) (by omega) N
  have h₂ : ∀ v ∈ N, 1 ≤ w698702 v 2 (g - f * X) := by
    intro v w573381
    have hv' := hfix v w573381
    induction v using OnePoint.rec with
    | infty =>
      simp only [w164349, w982457] at hv' ⊢
      omega
    | coe v =>
      simp only [w430180, w203885] at hv' ⊢
      have w432456 : (g - C v * f).IsRoot v := by
        by_contra hr
        exact hv' (rootMultiplicity_eq_zero hr)
      refine (rootMultiplicity_pos hq).2 ?_
      simpa [mul_comm] using w432456
  have h₃ := Finset.sum_le_sum h₂
  rw [Finset.sum_const, h3] at h₃
  simp only [smul_eq_mul] at h₃
  omega

end w357961.w080701.w086414
