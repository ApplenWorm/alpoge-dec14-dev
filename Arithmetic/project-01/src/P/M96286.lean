import P.M02337

noncomputable section

open MvPolynomial

namespace w341306.w776185

namespace w800264
variable {n m : ℕ} {P : w704041 n}

theorem v563462 (h : P.IsHomogeneous m) (c : ℂ) (x : Fin n → ℂ) : eval (c • x) P = c ^ m * eval x P := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ a b => rw [map_add, map_add, a, b, mul_add]
  | monomial α r e =>
    rw [eval_monomial, eval_monomial, ← e, mul_left_comm]
    simp [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

theorem bound (h : P.IsHomogeneous m) {x : Fin n → ℂ} (hx : ‖x‖ ≤ 1) (i : Fin n) : ‖eval x (pderiv i P)‖ ≤ m * size P := by
  conv_lhs => rw [P.as_sum, map_sum, map_sum]
  rw [size, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun α a => ?_
  have l : α i ≤ m := (Finsupp.le_weight (1 : Fin n → ℕ) one_ne_zero α).trans_eq (h (mem_support_iff.1 a))
  rw [pderiv_monomial, eval_monomial, norm_mul, norm_mul, Complex.norm_natCast, mul_comm (m : ℝ), Finsupp.prod, norm_prod]
  refine (mul_le_of_le_one_right (by positivity) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_)).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.2 l) (norm_nonneg _))
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm x j).trans hx)
end w800264

theorem w803812 : w064238 → w838211 → w296456 := by
  intro _ w942729 n d F d1 hF
  obtain ⟨a, a0, ha⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).exists_forall_le' (f := fun x => ‖fun i => eval x (pderiv i F)‖) (a := 0)
    (continuous_pi fun i => continuous_eval _).norm.continuousOn fun x hx => norm_pos_iff.2 fun z => by
      rw [(w942729 n d F d1 hF.1).1.1 hF.2 x (congrFun z)] at hx
      simp at hx
  have d0 : (0 : ℝ) < d := Nat.cast_pos.2 d1
  refine ⟨a / 2 / d, by positivity, a / 2, by positivity, fun ζ hζ s => ?_⟩
  have h := hF.1.add hζ
  have key : ∀ x : Fin n → ℂ, x ≠ 0 → a / 2 * ‖x‖ ^ (d - 1) ≤ ‖fun i => eval x (pderiv i (F + ζ))‖ := fun x x0 => by
    obtain ⟨u, u1, e⟩ : ∃ u : Fin n → ℂ, ‖u‖ = 1 ∧ x = (‖x‖ : ℂ) • u :=
      ⟨_, norm_smul_inv_norm (𝕜 := ℂ) x0, (smul_inv_smul₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 x0)) x).symm⟩
    have e' : (fun i => eval x (pderiv i (F + ζ))) = (‖x‖ : ℂ) ^ (d - 1) • fun i => eval u (pderiv i (F + ζ)) :=
      funext fun i => (congrArg (eval · _) e).trans (w800264.v563462 h.pderiv _ u)
    have b : ‖fun i => eval u (pderiv i ζ)‖ ≤ a / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      (w800264.bound hζ u1.le i).trans ((lt_div_iff₀' d0).1 s).le
    have c := norm_sub_le (fun i => eval u (pderiv i (F + ζ))) fun i => eval u (pderiv i ζ)
    rw [show ((fun i => eval u (pderiv i (F + ζ))) - fun i => eval u (pderiv i ζ)) = fun i => eval u (pderiv i F) from
      funext fun i => by simp] at c
    have := ha u (mem_sphere_zero_iff_norm.2 u1)
    rw [e', norm_smul, norm_pow, Complex.norm_real, norm_norm, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨⟨h, (w942729 n d _ d1 h).1.2 fun x z => by_contra fun x0 => ?_⟩, fun x => ?_⟩
  · have := key x x0
    rw [show (fun i => eval x (pderiv i (F + ζ))) = 0 from funext z, norm_zero] at this
    exact this.not_gt (mul_pos (by positivity) (pow_pos (norm_pos_iff.2 x0) _))
  · rcases eq_or_ne x 0 with rfl | x0
    · simp
    · exact mul_le_mul_of_nonneg_right (key x x0) (norm_nonneg _)

end w341306.w776185
