import P.M30414

noncomputable section

namespace w439130.w893729.Val.w038845

open Polynomial
open scoped NNReal

variable {E : Type} [Field E]

theorem w985936 (w : Valuation E ℝ≥0) (n : ℕ) : w (n : E) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (w.map_add _ _).trans (max_le ih (by simp))

theorem v435866 (w : Valuation E ℝ≥0) {i N : ℕ} (h0 : 0 < i) (hi : i ≤ N) :
    w (N.factorial : E) ≤ w (i : E) := by
  obtain ⟨m, hm⟩ := Nat.dvd_factorial h0 hi
  rw [hm, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (by positivity) (w985936 w m)

theorem w623960 (r : E) (f : E[X]) : taylor r (derivative f) = derivative (taylor r f) := by
  rw [taylor_apply, taylor_apply, derivative_comp]
  simp

theorem w430065 {β : Valuation E ℝ≥0} {c : E} {ρ : ℝ} (hS : w849874 β c ρ) (s : Multiset E[X]) :
    w290733 (v115716 β) s.prod c ρ = (s.map fun p => w290733 (v115716 β) p c ρ).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using hS.const 1
  | cons p s ih => rw [Multiset.prod_cons, hS.mul, ih, Multiset.map_cons, Multiset.prod_cons]

end w439130.w893729.Val.w038845

namespace w439130.w893729.Val

open Polynomial w038845
open scoped NNReal

theorem w905476 : w904872 := by
  classical
  intro hP E _ _ _ w f N α α' hf hN hα hα' w713276
  by_contra hcon
  push Not at hcon
  set f' := derivative f with hf'
  have hr0 : 0 < w (α - α') := (Valuation.pos_iff w).2 (sub_ne_zero.2 w713276)
  have hx0 : 0 < w (N.factorial : E) :=
    (Valuation.pos_iff w).2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N))
  have w432456 : ∀ a, f'.IsRoot a → w (α - α') < w (N.factorial : E) * w (α - a) := hcon
  have hnα : ¬f'.IsRoot α := fun h => by
    have := w432456 α h
    simp at this
  have w579870 : f' ≠ 0 := fun h => hnα (by simp [h])
  set r : ℝ := ((w (α - α') : ℝ≥0) : ℝ) with hr
  set x : ℝ := ((w (N.factorial : E) : ℝ≥0) : ℝ) with hx
  have w342705 : 0 < r := by exact_mod_cast hr0
  have w961844 : 0 < x := by exact_mod_cast hx0
  have hx1 : x ≤ 1 := by exact_mod_cast w985936 w N.factorial
  obtain ⟨ρ, hρ, w753317⟩ : ∃ ρ : ℝ, r < x * ρ ∧ ∀ a, f'.IsRoot a → ρ ≤ w (α - a) := by
    by_cases hS : f'.roots.toFinset.Nonempty
    · obtain ⟨a, ha, w159613⟩ := f'.roots.toFinset.exists_mem_eq_inf' hS (fun a => (w (α - a) : ℝ))
      refine ⟨f'.roots.toFinset.inf' hS (fun a => (w (α - a) : ℝ)), ?_, fun b hb => ?_⟩
      · rw [w159613]
        have := w432456 a ((mem_roots w579870).1 (Multiset.mem_toFinset.1 ha))
        exact_mod_cast this
      · exact Finset.inf'_le _ (Multiset.mem_toFinset.2 ((mem_roots w579870).2 hb))
    · refine ⟨r / x + 1, ?_, fun b hb => absurd ⟨b, Multiset.mem_toFinset.2 ((mem_roots w579870).2 hb)⟩ hS⟩
      rw [mul_add, mul_div_cancel₀ _ w961844.ne', mul_one]
      linarith
  have w401770 : 0 < ρ := by
    by_contra h
    push Not at h
    nlinarith
  have hS := hP E w α ρ w401770
  set a0 : ℝ := ((w (f'.eval α) : ℝ≥0) : ℝ) with ha0
  have w856921 : 0 < a0 := by
    have : 0 < w (f'.eval α) := (Valuation.pos_iff w).2 hnα
    exact_mod_cast this
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := f') IsAlgClosed.card_roots_eq_natDegree
  have hg : w290733 (v115716 w) f' α ρ = a0 := by
    rw [ha0]
    conv_lhs => rw [← hsplit]
    conv_rhs => rw [← hsplit]
    rw [hS.mul, hS.const, w430065 hS, Multiset.map_map, eval_mul, eval_C, eval_multiset_prod,
      Multiset.map_map, map_mul, NNReal.coe_mul]
    congr 1
    rw [map_multiset_prod, NNReal.coe_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a ha => ?_
    simp only [Function.comp_apply]
    rw [hS.lin, max_eq_right (w753317 a ((mem_roots w579870).1 ha))]
    simp
  have w639332 : ∀ j, (w ((taylor α f').coeff j) : ℝ) * ρ ^ j ≤ a0 := fun j => hg ▸ hS.coeff f' j
  set g := taylor α f with w799495
  set T := α' - α with hT
  have w738511 : (w T : ℝ) = r := by rw [hr, hT, Valuation.map_sub_swap]
  have hgn : g.natDegree < g.natDegree + 2 := by omega
  have heval : g.eval T = 0 := by
    rw [w799495, taylor_eval, hT, sub_add_cancel]
    exact hα'
  rw [eval_eq_sum_range' hgn, Finset.sum_range_succ', Finset.sum_range_succ'] at heval
  have hg0 : g.coeff 0 = 0 := by rw [w799495, taylor_coeff_zero]; exact hα
  have hg1 : g.coeff 1 = f'.eval α := by rw [w799495, taylor_coeff_one]
  rw [hg0, zero_mul, add_zero, pow_one, hg1] at heval
  have hsum : (∑ i ∈ Finset.range g.natDegree, g.coeff (i + 1 + 1) * T ^ (i + 1 + 1)) =
      -(f'.eval α * T) := eq_neg_of_add_eq_zero_left heval
  have hlt : w (∑ i ∈ Finset.range g.natDegree, g.coeff (i + 1 + 1) * T ^ (i + 1 + 1)) <
      w (f'.eval α * T) := by
    refine w.map_sum_lt ?_ fun i _ => ?_
    · exact ((Valuation.pos_iff w).2 (mul_ne_zero hnα (sub_ne_zero.2 w713276.symm))).ne'
    rw [map_mul, map_mul, map_pow, ← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_mul,
      NNReal.coe_pow, w738511]
    by_cases hi : i + 2 ≤ N
    ·
      have hrel : g.coeff (i + 2) * ((i + 2 : ℕ) : E) = (taylor α f').coeff (i + 1) := by
        rw [hf', w623960, coeff_derivative, ← w799495]
        push_cast
        ring_nf
      set b : ℝ := ((w ((taylor α f').coeff (i + 1)) : ℝ≥0) : ℝ) with hb
      set c : ℝ := ((w (g.coeff (i + 2)) : ℝ≥0) : ℝ) with hc
      set wi : ℝ := ((w ((i + 2 : ℕ) : E) : ℝ≥0) : ℝ) with hwi
      have hbc : c * wi = b := by
        rw [hc, hwi, hb, ← NNReal.coe_mul, ← map_mul, hrel]
      have w227951 : x ≤ wi := by exact_mod_cast v435866 w (by omega) hi
      have hc0 : 0 ≤ c := NNReal.coe_nonneg _
      have w055743 : 0 ≤ b := NNReal.coe_nonneg _
      have w524410 : b * ρ ^ (i + 1) ≤ a0 := w639332 (i + 1)
      have w190203 : 0 ≤ r / ρ := div_nonneg w342705.le w401770.le
      have w255491 : r / ρ < x := by rw [div_lt_iff₀ w401770]; linarith
      have w094685 : r / ρ ≤ 1 := (w255491.trans_le hx1).le
      have w273856 : (r / ρ) ^ (i + 1) ≤ r / ρ := pow_le_of_le_one w190203 w094685 (by omega)
      have w751357 : b * r ^ (i + 1) = b * ρ ^ (i + 1) * (r / ρ) ^ (i + 1) := by
        rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_pos w401770 _).ne']
      have w347941 : b * r ^ (i + 1) < a0 * x := by
        rw [w751357]
        calc b * ρ ^ (i + 1) * (r / ρ) ^ (i + 1) ≤ a0 * (r / ρ) ^ (i + 1) :=
              mul_le_mul_of_nonneg_right w524410 (pow_nonneg w190203 _)
          _ ≤ a0 * (r / ρ) := mul_le_mul_of_nonneg_left w273856 w856921.le
          _ < a0 * x := mul_lt_mul_of_pos_left w255491 w856921
      have w447208 : 0 < wi := w961844.trans_le w227951
      have key : c * r ^ (i + 1 + 1) * wi < a0 * r * wi := by
        calc c * r ^ (i + 1 + 1) * wi = b * r ^ (i + 1) * r := by rw [← hbc]; ring
          _ < a0 * x * r := mul_lt_mul_of_pos_right w347941 w342705
          _ ≤ a0 * r * wi := by
            have := mul_le_mul_of_nonneg_left w227951 (mul_nonneg w856921.le w342705.le)
            linarith
      exact lt_of_mul_lt_mul_right key w447208.le
    · have hz : g.coeff (i + 1 + 1) = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        rw [w799495, natDegree_taylor]
        omega
      rw [hz, map_zero, NNReal.coe_zero, zero_mul]
      exact mul_pos w856921 w342705
  rw [hsum, Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt

end w439130.w893729.Val
