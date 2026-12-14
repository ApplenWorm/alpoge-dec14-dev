module
public import P.M64846

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace w357961.w080701.w086414

variable {k : Type} [Field k]

theorem w318774 (f g : k[X]) (c : k) : wronskian f (g - C c * f) = wronskian f g := by
  simp only [wronskian, derivative_sub, derivative_C_mul]
  ring

theorem w159173 {f g : k[X]} (hW : wronskian f g ≠ 0) :
    (wronskian f g).natDegree + 2 ≤ 2 * w555703 f g := by
  have hf := w498229 f g
  have hg := w478139 f g
  rcases hf.lt_or_eq with hlt | heq
  · have := natDegree_wronskian_lt_add hW
    omega
  have w029106 : f ≠ 0 := by
    rintro rfl
    exact hW (wronskian_zero_left g)
  have hlc : f.coeff (w555703 f g) ≠ 0 := by
    rw [← heq, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr w029106
  obtain ⟨c, hc⟩ : ∃ c, c * f.coeff (w555703 f g) = g.coeff (w555703 f g) := ⟨_, div_mul_cancel₀ _ hlc⟩
  have hh : (g - C c * f).natDegree ≤ w555703 f g - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    obtain rfl | hn' : n = w555703 f g ∨ w555703 f g < n := by omega
    · rw [coeff_sub, coeff_C_mul, hc, sub_self]
    · rw [coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hg.trans_lt hn'),
        coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
  have hW' : wronskian f (g - C c * f) ≠ 0 := by rwa [w318774]
  have := natDegree_wronskian_lt_add hW'
  rw [w318774] at this
  omega

theorem w246280 {f g : k[X]} (hW : wronskian f g ≠ 0) (v : OnePoint k) :
    w698702 v (w555703 f g) (w465446 v f g) ≤ w698702 v (2 * w555703 f g - 2) (wronskian f g) + 1 := by
  induction v using OnePoint.rec with
  | infty =>
    rw [w982457, w164349, w164349]
    have h1 := w159173 hW
    have h2 := natDegree_wronskian_lt_add hW
    have h3 := w478139 f g
    omega
  | coe c =>
    rw [w203885, w430180, w430180]
    have hdvd := pow_rootMultiplicity_dvd (g - C c * f) c
    have hd : (X - C c) ^ (rootMultiplicity c (g - C c * f) - 1) ∣ wronskian f g := by
      rw [← w318774 f g c, wronskian]
      exact dvd_sub (dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd hdvd) _)
        (dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.sub_le _ _)).trans hdvd) _)
    have := (le_rootMultiplicity_iff hW).mpr hd
    omega

theorem w715205 {f g : k[X]} (hW : wronskian f g ≠ 0) (N : Finset (OnePoint k)) :
    ∑ v ∈ N, w698702 v (w555703 f g) (w465446 v f g) + 2 ≤ 2 * w555703 f g + N.card := by
  have w795580 := w159173 hW
  have hsum := w423971 hW (show (wronskian f g).natDegree ≤ 2 * w555703 f g - 2 by omega) N
  have hle : ∑ v ∈ N, w698702 v (w555703 f g) (w465446 v f g) ≤
      ∑ v ∈ N, (w698702 v (2 * w555703 f g - 2) (wronskian f g) + 1) :=
    Finset.sum_le_sum fun v _ => w246280 hW v
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hle
  omega

theorem w413018 {f g : k[X]} (hD : w555703 f g = 1) {N : Finset (OnePoint k)} (h3 : N.card = 3)
    (hfix : ∀ v ∈ N, w698702 v 1 (w465446 v f g) ≠ 0) : g = f * X := by
  have hf := w498229 f g
  have hg := w478139 f g
  rw [hD] at hf hg
  by_contra w713276
  have hP : g - f * X ≠ 0 := sub_ne_zero.mpr w713276
  have hfX : (f * X).natDegree ≤ f.natDegree + 1 :=
    natDegree_mul_le.trans (Nat.add_le_add_left natDegree_X_le _)
  have w704251 : ∀ n, g.natDegree ≤ n → f.natDegree + 1 ≤ n → (g - f * X).natDegree ≤ n :=
    fun n h1 h2 => (natDegree_sub_le _ _).trans (max_le h1 (hfX.trans h2))
  have key : ∀ v ∈ N, 1 ≤ w698702 v 2 (g - f * X) := by
    intro v w573381
    have hv' := hfix v w573381
    induction v using OnePoint.rec with
    | infty =>
      rw [w982457, w164349] at hv'
      rw [w164349]
      have := w704251 1 (by omega) (by omega)
      omega
    | coe c =>
      rw [w203885, w430180] at hv'
      rw [w430180]
      have hr := (rootMultiplicity_pos'.mp (Nat.pos_of_ne_zero hv')).2
      apply (rootMultiplicity_pos hP).mpr
      simp only [IsRoot, eval_sub, eval_mul, eval_C, eval_X] at hr ⊢
      linear_combination hr
  have hsum := w423971 hP (w704251 2 (by omega) (by omega)) N
  have hcard := Finset.card_nsmul_le_sum N _ 1 key
  rw [smul_eq_mul, mul_one] at hcard
  omega

end w357961.w080701.w086414
