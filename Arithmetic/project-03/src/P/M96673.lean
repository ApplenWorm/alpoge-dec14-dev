import P.M16422

noncomputable section

namespace w439130.v447140.v204334

open w439130.v447140.v804606 Polynomial

theorem w900749 {R : ℂ[X]} {n : ℕ} (hR : R.natDegree < n) {x : ℝ}
    (hx : 1 ≤ x) :
    ‖R.eval (x : ℂ)‖ ≤ (∑ k ∈ Finset.range n, ‖R.coeff k‖) * x ^ (n - 1) := by
  rw [eval_eq_sum_range' hR, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))) (norm_nonneg _)

theorem w770654 {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (hinj : Function.Injective β) (w814361 : ∀ i, β i ≠ 0) (w307765 : ∀ i, Q i ≠ 0) (hs : 0 < s)
    (hconj : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ))
    (hS : ¬w389237 β Q) (hL : ¬w643925 β Q) :
    1 ≤ w146320 β Q ∧ ∃ j ∈ w141269 β,
      β j ≠ (w966123 β : ℂ) ∧ (Q j).natDegree = w146320 β Q := by
  have hL' : ∀ m, 0 ≤ w570454 β Q m := fun m => not_lt.mp fun h => hL ⟨m, h⟩
  have hnorm : ∀ i ∈ w141269 β, ‖β i‖ = w966123 β :=
    fun i hi => (Finset.mem_filter.mp hi).2
  obtain ⟨i0, -, w802658⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨⟨0, hs⟩, Finset.mem_univ _⟩ fun i => ‖β i‖₊
  have w037571 : i0 ∈ w141269 β := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    unfold w966123
    rw [w802658]
    exact (coe_nnnorm _).symm
  have hρ : 0 < w966123 β := by
    rw [← hnorm i0 w037571]
    exact norm_pos_iff.mpr (w814361 i0)
  obtain ⟨w271445, w623179, hj0⟩ := Finset.exists_mem_eq_sup (w141269 β) ⟨i0, w037571⟩
    fun i => (Q i).natDegree
  change w146320 β Q = (Q w271445).natDegree at hj0
  have hle : ∀ i ∈ w141269 β, (Q i).natDegree ≤ w146320 β Q :=
    fun i hi => Finset.le_sup (f := fun i => (Q i).natDegree) hi
  have he1 : 1 ≤ w146320 β Q := by
    by_contra he
    have he0 : w146320 β Q = 0 := by omega
    refine hS ⟨0, fun x _ m => ?_⟩
    have w528567 : w035868 β Q x m = w570454 β Q m := by
      unfold w035868 w570454
      rw [he0]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hdi : (Q i).natDegree = 0 := by
        have := hle i hi
        omega
      rw [eq_C_of_natDegree_eq_zero hdi, eval_C, coeff_C_zero]
    rw [w528567]
    exact hL' m
  refine ⟨he1, ?_⟩
  by_contra hcon
  push_neg at hcon
  have htop : ∀ i ∈ w141269 β, (Q i).natDegree = w146320 β Q →
      β i = (w966123 β : ℂ) := fun i hi hd => by
    by_contra h
    exact hcon i hi h hd
  have w896055 : β w271445 = (w966123 β : ℂ) := htop w271445 w623179 hj0.symm
  have w800715 : ∀ i ∈ (w141269 β).erase w271445, (Q i).natDegree < w146320 β Q := by
    intro i hi
    obtain ⟨w713276, w467582⟩ := Finset.mem_erase.mp hi
    exact lt_of_le_of_ne (hle i w467582) fun hd => w713276 (hinj ((htop i w467582 hd).trans w896055.symm))
  obtain ⟨j, hj, w871645⟩ := hconj w271445
  have w771486 : j = w271445 := hinj (by rw [hj, w896055, Complex.conj_ofReal])
  rw [w771486] at w871645
  obtain ⟨c, hc⟩ : ∃ c, (Q w271445).coeff (w146320 β Q) = c := ⟨_, rfl⟩
  have w811327 : (c.re : ℂ) = c := by
    rw [← Complex.conj_eq_iff_re, ← hc]
    have := congrArg (fun P => P.coeff (w146320 β Q)) w871645
    simp only [coeff_map] at this
    exact this.symm
  have hc0 : c ≠ 0 := by
    rw [← hc, hj0]
    exact leadingCoeff_ne_zero.mpr (w307765 w271445)
  have hlead : ∀ m, w570454 β Q m = c.re * w966123 β ^ m := by
    intro m
    unfold w570454
    rw [← Finset.add_sum_erase _ _ w623179,
      Finset.sum_eq_zero fun i hi => by rw [coeff_eq_zero_of_natDegree_lt (w800715 i hi), zero_mul],
      add_zero, w896055, hc, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have w180670 : 0 < c.re := by
    have h0 := hL' 0
    rw [hlead, pow_zero, mul_one] at h0
    refine lt_of_le_of_ne h0 fun h => hc0 ?_
    rw [← w811327, ← h, Complex.ofReal_zero]
  apply hS
  obtain ⟨R, hR⟩ : ∃ R, (Q w271445).eraseLead = R := ⟨_, rfl⟩
  have w914978 : R.natDegree < w146320 β Q := by
    have := eraseLead_natDegree_le (Q w271445)
    rw [hR] at this
    omega
  have w868916 : Q w271445 = R + C c * X ^ w146320 β Q := by
    have := eraseLead_add_C_mul_X_pow (Q w271445)
    rw [hR, leadingCoeff, ← hj0, hc] at this
    exact this.symm
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (∑ k ∈ Finset.range (w146320 β Q), ‖R.coeff k‖) +
      ∑ i ∈ (w141269 β).erase w271445,
        ∑ k ∈ Finset.range (w146320 β Q), ‖(Q i).coeff k‖ := ⟨_, rfl⟩
  refine ⟨max 1 (M / c.re), fun x hx m => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have w755455 : M ≤ x * c.re := (div_le_iff₀ w180670).mp ((le_max_right _ _).trans hx)
  have w586188 : ∀ i ∈ w141269 β, ‖β i ^ m‖ = w966123 β ^ m :=
    fun i hi => by rw [norm_pow, hnorm i hi]
  have hsum : ∑ i ∈ w141269 β, (Q i).eval (x : ℂ) * β i ^ m =
      ((x ^ w146320 β Q * w966123 β ^ m : ℝ) : ℂ) * c +
        (R.eval (x : ℂ) * β w271445 ^ m +
          ∑ i ∈ (w141269 β).erase w271445, (Q i).eval (x : ℂ) * β i ^ m) := by
    rw [← Finset.add_sum_erase _ _ w623179, w868916, eval_add, eval_mul, eval_C, eval_pow, eval_X,
      w896055]
    push_cast
    ring
  have hw : ‖R.eval (x : ℂ) * β w271445 ^ m +
      ∑ i ∈ (w141269 β).erase w271445, (Q i).eval (x : ℂ) * β i ^ m‖ ≤
        M * x ^ (w146320 β Q - 1) * w966123 β ^ m := by
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖R.eval (x : ℂ) * β w271445 ^ m‖ ≤ (∑ k ∈ Finset.range (w146320 β Q),
        ‖R.coeff k‖) * x ^ (w146320 β Q - 1) * w966123 β ^ m := by
      rw [norm_mul, w586188 w271445 w623179]
      exact mul_le_mul_of_nonneg_right (w900749 w914978 hx1)
        (pow_nonneg hρ.le _)
    have h2 : ‖∑ i ∈ (w141269 β).erase w271445, (Q i).eval (x : ℂ) * β i ^ m‖ ≤
        (∑ i ∈ (w141269 β).erase w271445, ∑ k ∈ Finset.range (w146320 β Q),
          ‖(Q i).coeff k‖) * x ^ (w146320 β Q - 1) * w966123 β ^ m := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [norm_mul, w586188 i (Finset.mem_of_mem_erase hi)]
      exact mul_le_mul_of_nonneg_right
        (w900749 (w800715 i hi) hx1) (pow_nonneg hρ.le _)
    calc _ ≤ _ := add_le_add h1 h2
      _ = _ := by rw [hM]; ring
  unfold w035868
  rw [hsum, Complex.add_re, Complex.re_ofReal_mul]
  have w795422 := (abs_le.mp (Complex.abs_re_le_norm (R.eval (x : ℂ) * β w271445 ^ m +
    ∑ i ∈ (w141269 β).erase w271445, (Q i).eval (x : ℂ) * β i ^ m))).1
  have w462571 : x ^ w146320 β Q = x ^ (w146320 β Q - 1) * x :=
    (pow_sub_one_mul (by omega) x).symm
  have w728137 : 0 ≤ x ^ (w146320 β Q - 1) * w966123 β ^ m * (x * c.re - M) :=
    mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hρ.le _))
      (sub_nonneg.mpr w755455)
  rw [w462571]
  nlinarith [w795422, hw, w728137]

theorem w407836 (hcan : w816185) : w160861 := by
  intro k H a u hu r hr s β Q w365541 hs hS hL
  exact w770654 w365541.1 w365541.2.1 w365541.2.2.1 hs
    (hcan k H a u hu r hr s β Q w365541).2.2 hS hL

end w439130.v447140.v204334
