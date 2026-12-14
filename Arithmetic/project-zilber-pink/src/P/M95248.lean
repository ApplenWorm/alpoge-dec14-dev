import P.M79439
import P.M47853

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w296983
open MvPolynomial w060607

theorem v952775 {t L R a : ℕ} (b : 1000 ≤ t) (r : R ≤ t) (n : a ≤ t) (l : L ≤ t) : t * ((1000 ^ R) ^ a * ((R + 1) * (L * t ^ R))) ≤ w857491^[3] t := by
  have p := w962675 t
  have p' := w962675 (w857491 t)
  have e1 : (1000 ^ R) ^ a ≤ w857491 (w857491 t) := v049081 ((v049081 (by omega) (by omega)).trans le_self_add) (by omega)
  have e2 : t ^ R ≤ w857491 t := v049081 (by omega) (by omega)
  refine le_trans ?_ (v049081 (a := w857491 (w857491 t) + 2) (b := 5) le_rfl (by omega))
  rw [pow_succ', pow_succ', pow_succ', sq]
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))))
theorem w324574 {s a R : ℕ} {ζ : V s} {F} (o : w580223 ζ F) (b : w524132 R) (n : a ≤ R) {f : V a → ℂ} (h : w822690 ζ R (w544874 1000 a) f) {σ : ℤ} (u : σ * σ = 1)
    (d : DifferentiableOn ℂ (fun y => f y ^ σ) (w544874 1000 a)) : ∀ y ∈ w544874 900 a, ‖f y ^ σ‖ * ∏ j, ‖y j‖ ^ R ≤ (F^[2] R : ℕ) := fun y m => by
  obtain ⟨Q, z, q, e⟩ := h
  have r : R ≤ F R := o.v124077 R
  have r' : 1000 ≤ F R := le_trans (by decide) (le_trans b r)
  have c0 : s ≤ F R := o.w042251 0 R
  have l := z.w954871 (r.trans (w962675 _)) (by rw [Fintype.card_option, Fintype.card_fin]; nlinarith [v032406 (F R)])
  obtain ⟨k, i, j⟩ := (optionEquivLeft ℂ _ Q).support.exists_max_image (fun i => σ * i)
    (Polynomial.support_nonempty.2 ((map_ne_zero_iff _ (optionEquivLeft ℂ _).injective).2 q))
  have c : (optionEquivLeft ℂ _ Q).support.card ≤ R + 1 := (Polynomial.card_supp_le_succ_natDegree _).trans
    (Nat.succ_le_succ ((natDegree_optionEquivLeft ℂ Q).trans_le ((degreeOf_le_totalDegree _ _).trans z.v957260)))
  have p : F R ≤ w857491^[2] (w857491 (F R)) := (w962675 (F R)).trans (w761155 (Nat.zero_le 2) (w857491 (F R)))
  refine (v964276 a _ _ ((R + 1 : ℕ) * ((w857491^[2] (w857491 (F R)) : ℕ) * (F R : ℝ) ^ R)) (Polynomial.mem_support_iff.1 i) (l.v325187 k).v957260
    (fun w => by rw [optionEquivLeft_coeff_coeff]; exact z.lo o) (Nat.cast_nonneg _) d (fun x m => (w744003 (n := fun i => σ * i)
      (c := fun i => eval x ((optionEquivLeft ℂ _ Q).coeff i)) i (fun l c => (j l (Finset.mem_of_mem_erase c)).lt_of_ne fun e =>
        Finset.ne_of_mem_erase c (Nat.cast_injective (R := ℤ) (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one u) e))) ?g1 fun i => (l.v325187 i).w214703
          (Nat.one_le_cast.2 (show 1 ≤ F R by omega)) (fun i => (o.up.2 i).trans (Nat.cast_le.2 (o.w085608 0 R)))
          fun i => (m i).2.le.trans (Nat.ofNat_le_cast.2 r')).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c) (by positivity))) y m).trans ?g2
  case g1 =>
    simp only [← zpow_mul, ← mul_assoc, u, one_mul, zpow_natCast]
    rw [← e x m, optionEquivLeft_elim_eval, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  case g2 =>
    have := (Nat.mul_le_mul p (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p R))))).trans
      (v952775 (r'.trans p) (r.trans p) ((n.trans r).trans p) le_rfl)
    replace this : _ ≤ F^[2] R := o.w181628 (j := 6) (k := 1) b this
    exact_mod_cast this
theorem w609506 : w153551 := fun _ _ _ _ o b _ n f d h => by
  simpa only [zpow_one] using w324574 o b n h (mul_one 1) (by simpa only [zpow_one] using d.differentiableOn)
end w399838.v999912.w296983
