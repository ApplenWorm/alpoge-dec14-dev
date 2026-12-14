module
public import P.M22568

@[expose] public section

namespace w387988

open Real

private lemma w156687 (x k : ℤ) : 0 < w537826 x k := by
  unfold w537826
  refine Finset.prod_pos fun p hp => ?_
  have hp0 := (Nat.prime_of_mem_primeFactors hp).pos
  split_ifs <;> positivity

private lemma w819129 (W : WeierstrassCurve ℤ) :
    |W.Δ| ≤ max (|W.c₄| ^ 3) (W.c₆ ^ 2) := by
  have hc : 1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2 := W.c_relation
  have ha : |W.c₄ ^ 3| = |W.c₄| ^ 3 := abs_pow _ _
  have h3 := le_abs_self (W.c₄ ^ 3)
  have h4 := neg_abs_le (W.c₄ ^ 3)
  have w911673 := sq_nonneg W.c₆
  have m1 := le_max_left (|W.c₄| ^ 3) (W.c₆ ^ 2)
  have w066881 := le_max_right (|W.c₄| ^ 3) (W.c₆ ^ 2)
  rw [ha] at h3 h4
  rw [abs_le]
  constructor <;> linarith

private lemma w605454 (W : WeierstrassCurve ℤ) :
    w019674 (W.map (Int.castRingHom ℂ)) = ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) := by
  simp only [w019674, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, eq_intCast,
    Complex.norm_intCast]
  push_cast
  rw [sq_abs]

private lemma w418080 (W : WeierstrassCurve ℤ) :
    ‖(W.map (Int.castRingHom ℂ)).Δ‖ = ((|W.Δ| : ℤ) : ℝ) := by
  rw [WeierstrassCurve.map_Δ, eq_intCast, Complex.norm_intCast]
  push_cast
  rfl

private lemma w877953 {δ s : ℝ} (w522544 : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 ≤ s) :
    log (1 + s) ≤ δ * s - log δ := by
  have he : 1 + s ≤ exp (δ * s) / δ := by
    rw [le_div_iff₀ w522544]
    have := add_one_le_exp (δ * s)
    nlinarith
  calc log (1 + s) ≤ log (exp (δ * s) / δ) := log_le_log (by linarith) he
    _ = δ * s - log δ := by rw [log_div (exp_pos _).ne' w522544.ne', log_exp]

theorem w592478 : w165748 := by
  intro w285542 hUp w052138 δ' w472162
  obtain ⟨C0, w819175⟩ := hUp
  set δ : ℝ := min δ' 1 / 100 with hδ
  have w522544 : 0 < δ := by positivity
  have hδ1 : 100 * δ ≤ 1 := by rw [hδ]; have := min_le_right δ' 1; linarith
  have hδ2 : 100 * δ ≤ δ' := by rw [hδ]; have := min_le_left δ' 1; linarith
  obtain ⟨C1, w821773⟩ := w052138 δ w522544
  set K : ℝ := log (max C0 1) + 2 * C1 - log δ with hK
  refine ⟨exp (12 * |K|), fun W hΔ w159613 => ?_⟩
  have hM := w819129 W
  have w289730 : (1 : ℤ) ≤ |W.Δ| := Int.one_le_abs hΔ
  have w329909 := w605454 W
  have w072167 := w418080 W
  set w476770 := W.map (Int.castRingHom ℂ)
  set S := w019674 w476770
  have hS1 : 1 ≤ S := by rw [w329909]; exact_mod_cast w289730.trans hM
  have hS0 : 0 < S := by linarith
  have w404556 : 1 ≤ ‖w476770.Δ‖ := by rw [w072167]; exact_mod_cast w289730
  have w973945 : ‖w476770.Δ‖ ≤ S := by rw [w072167, w329909]; exact_mod_cast hM
  have w018160 : w476770.Δ ≠ 0 := by
    intro h
    rw [h, norm_zero] at w404556
    linarith
  set A := w019722 w476770
  have hp : 0 < S ^ (-(1 / 6 : ℝ)) := rpow_pos_of_pos hS0 _
  have w671926 : 0 < A := lt_of_lt_of_le hp (w285542 w476770 w018160)
  set s := log S with hs
  have hs0 : 0 ≤ s := log_nonneg hS1
  have w094685 : 1 ≤ S / ‖w476770.Δ‖ := by rw [le_div_iff₀ (by linarith)]; linarith
  have w190203 : 0 ≤ log (S / ‖w476770.Δ‖) := log_nonneg w094685
  have hqs : log (S / ‖w476770.Δ‖) ≤ s := log_le_log (by linarith) (div_le_self hS0.le w404556)
  have w020695 : A ≤ max C0 1 * (S ^ (-(1 / 6 : ℝ)) * (1 + s)) := by
    calc A ≤ C0 * S ^ (-(1 / 6 : ℝ)) * (1 + log (S / ‖w476770.Δ‖)) := w819175 w476770 w018160
      _ = C0 * (S ^ (-(1 / 6 : ℝ)) * (1 + log (S / ‖w476770.Δ‖))) := by ring
      _ ≤ max C0 1 * (S ^ (-(1 / 6 : ℝ)) * (1 + s)) := by
        apply mul_le_mul (le_max_left _ _) _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) hp.le
  have w826553 : log A ≤ log (max C0 1) + -(1 / 6) * s + log (1 + s) := by
    have hm : 0 < max C0 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    calc log A ≤ log (max C0 1 * (S ^ (-(1 / 6 : ℝ)) * (1 + s))) := log_le_log w671926 w020695
      _ = log (max C0 1) + -(1 / 6) * s + log (1 + s) := by
        rw [log_mul hm.ne' (by positivity), log_mul hp.ne' (by positivity), log_rpow hS0]
        ring
  have w239942 := w877953 w522544 (by linarith) hs0
  have hN1 : (1 : ℝ) ≤ w445573 W := by exact_mod_cast w156687 W.c₄ W.Δ
  have hN : 0 < (w445573 W : ℝ) := by linarith
  set n := log (w445573 W : ℝ) with hn
  have w143865 : 0 ≤ n := log_nonneg hN1
  have hF : -(1 / 2) * log A ≤ (1 / 2 + δ) * n + C1 := w821773 W hΔ w159613
  have w745081 : (1 / 6 - δ) * s ≤ (1 + 2 * δ) * n + K := by rw [hK]; linarith
  have w930635 := le_abs_self K
  have key : (1 / 6 - δ) * s ≤ (1 / 6 - δ) * ((6 + δ') * n + 12 * |K|) := by
    nlinarith [mul_nonneg (mul_nonneg w143865 (sub_nonneg.2 hδ2)) (by linarith : (0 : ℝ) ≤ 1 / 6 - δ),
      mul_nonneg (abs_nonneg K) (by linarith : (0 : ℝ) ≤ 1 - 12 * δ),
      mul_nonneg (mul_nonneg w522544.le w143865) (by linarith : (0 : ℝ) ≤ 26 / 3 - 100 * δ)]
  have hsle : s ≤ (6 + δ') * n + 12 * |K| :=
    le_of_mul_le_mul_left key (by linarith)
  rw [max_eq_left hM, ← w329909, rpow_def_of_pos hN, ← exp_add, ← exp_log hS0]
  exact exp_le_exp.mpr (by rw [← hs, ← hn]; linarith)

end w387988
