import P.M00384

set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Metric

namespace w262270

variable {d : Type}

def w398963 (m : Option d →₀ ℕ) : d →₀ ℕ := Finsupp.comapDomain some m (Option.some_injective d).injOn

theorem w680286 (m : Option d →₀ ℕ) (i : d) : w398963 m i = m (some i) := by
  simp [w398963, Finsupp.comapDomain_apply]

theorem w475045 [Fintype d] (p : MvPolynomial d ℤ) (x : d → ℂ) :
    MvPolynomial.eval x (w965520 p) = ∑ m ∈ p.support, ((p.coeff m : ℤ) : ℂ) * ∏ i, x i ^ m i := by
  rw [w965520, MvPolynomial.eval_eq', MvPolynomial.support_map_of_injective _ (RingHom.injective_int _)]
  simp [MvPolynomial.coeff_map]

theorem w161156 [Fintype d] (p : MvPolynomial d ℤ) (a : d → ℤ) :
    MvPolynomial.eval (fun i => (a i : ℂ)) (w965520 p) = ((MvPolynomial.eval a p : ℤ) : ℂ) := by
  rw [w475045, MvPolynomial.eval_eq']
  push_cast
  rfl

theorem w636460 [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ) (hX : 2 ≤ X) (hS : v074912 X h) (h0 : h ≠ 0) :
    ∃ (a : d → ℤ) (ε : ℝ), 0 < ε ∧ (∀ i, |(a i : ℝ)| ≤ X) ∧ ∀ y ∈ ball (fun i => (a i : ℂ)) ε, ∀ z : ℂ, z ≠ 0 →
      ‖z‖ ≤ Real.exp (-X ^ 3) → MvPolynomial.eval (fun i => Option.elim i z y) (w965520 h) ≠ 0 := by
  classical
  obtain ⟨w795580, hsum⟩ := hS
  set S := h.support with w677583
  have hSn : S.Nonempty := Finset.nonempty_iff_ne_empty.2 (fun e => h0 (MvPolynomial.support_eq_empty.1 e))
  set w450000 := S.inf' hSn (fun m => m none) with w532320
  obtain ⟨m0, w754599, hm0⟩ := Finset.exists_mem_eq_inf' hSn (fun m => m none)
  set S0 := S.filter (fun m => m none = w450000) with hS0
  have w199078 : m0 ∈ S0 := Finset.mem_filter.2 ⟨w754599, hm0.symm⟩
  set J : MvPolynomial d ℤ := ∑ m ∈ S0, MvPolynomial.monomial (w398963 m) (h.coeff m) with w513829
  have w450480 : ∀ m ∈ S0, ∀ m' ∈ S0, w398963 m = w398963 m' → m = m' := by
    intro m hm m' hm' e
    ext i
    cases i with
    | none => rw [(Finset.mem_filter.1 hm).2, (Finset.mem_filter.1 hm').2]
    | some i =>
      have := DFunLike.congr_fun e i
      rwa [w680286, w680286] at this
  have w380577 : J.coeff (w398963 m0) = h.coeff m0 := by
    rw [w513829, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single m0]
    · simp
    · intro m hm w713276
      rw [if_neg]
      intro e
      exact w713276 (w450480 m hm m0 w199078 e)
    · intro hn
      exact absurd w199078 hn
  have w632629 : J ≠ 0 := by
    intro e
    have k := w380577
    rw [e, MvPolynomial.coeff_zero] at k
    exact (MvPolynomial.mem_support_iff.1 w754599) k.symm
  set N := ⌊X⌋₊ with hN
  have w490760 : h.totalDegree ≤ N := Nat.le_floor w795580
  have w258830 : ∀ m ∈ S, ∑ i : d, m (some i) ≤ N := by
    intro m hm
    have k := MvPolynomial.le_totalDegree hm
    have w475049 : ∑ i : d, m (some i) ≤ m.sum fun _ e => e := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option]
      omega
    exact w475049.trans ((le_of_eq_of_le (by rfl) k).trans w490760)
  have w950156 : ∀ i, J.degreeOf i < ((Finset.range (N + 1)).image (Nat.cast : ℕ → ℤ)).card := by
    intro i
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range, Nat.lt_succ_iff]
    rw [MvPolynomial.degreeOf_le_iff]
    intro s hs
    have w344415 := MvPolynomial.support_sum hs
    rw [Finset.mem_biUnion] at w344415
    obtain ⟨m, hm, w387345⟩ := w344415
    have := MvPolynomial.support_monomial_subset w387345
    rw [Finset.mem_singleton] at this
    subst this
    rw [w680286]
    have k := w258830 m (Finset.mem_filter.1 hm).1
    exact (Finset.single_le_sum (f := fun i : d => m (some i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans k
  obtain ⟨a, ha, w112085⟩ : ∃ a : d → ℤ, (∀ i, a i ∈ (Finset.range (N + 1)).image (Nat.cast : ℕ → ℤ)) ∧
      MvPolynomial.eval a J ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact w632629 (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset J _ w950156 hc)
  have w913887 : ∀ i, |(a i : ℝ)| ≤ X := by
    intro i
    obtain ⟨n, hn, e⟩ := Finset.mem_image.1 (ha i)
    rw [← e, Finset.mem_range] at *
    have : (n : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 hn
    push_cast
    rw [abs_of_nonneg (by positivity)]
    exact this.trans (Nat.floor_le (by linarith))
  set w046811 : d → ℂ := fun i => (a i : ℂ) with w943180
  have w286694 : 1 ≤ ‖MvPolynomial.eval w046811 (w965520 J)‖ := by
    rw [w943180, w161156, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs w112085
  have hcont : Continuous fun y : d → ℂ => MvPolynomial.eval y (w965520 J) := MvPolynomial.continuous_eval _
  obtain ⟨δ, hδ, w472162⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := w046811)) (1 / 2) (by norm_num)
  refine ⟨a, min δ 1, lt_min hδ one_pos, w913887, fun y hy z w333658 hz => ?_⟩
  have w166446 : dist y w046811 < δ := lt_of_lt_of_le hy (min_le_left _ _)
  have hy1 : dist y w046811 < 1 := lt_of_lt_of_le hy (min_le_right _ _)
  have w911215 : 1 / 2 ≤ ‖MvPolynomial.eval y (w965520 J)‖ := by
    have k := w472162 w166446
    rw [dist_eq_norm] at k
    have w475049 := norm_sub_norm_le (MvPolynomial.eval w046811 (w965520 J)) (MvPolynomial.eval y (w965520 J))
    rw [norm_sub_rev] at w475049
    linarith
  have hyb : ∀ i, ‖y i‖ ≤ Real.exp X := by
    intro i
    have w456038 : ‖y i - w046811 i‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm (y - w046811) i) (by rwa [← dist_eq_norm])
    have w475049 : ‖w046811 i‖ ≤ X := by
      rw [w943180]
      simp only [Complex.norm_intCast]
      exact w913887 i
    have w303567 : ‖y i‖ ≤ ‖y i - w046811 i‖ + ‖w046811 i‖ := by
      have := norm_add_le (y i - w046811 i) (w046811 i)
      rwa [sub_add_cancel] at this
    have w824431 := Real.add_one_le_exp X
    linarith
  have w922698 : ‖z‖ ≤ 1 := hz.trans (by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ X ^ 3 := pow_nonneg (by linarith) 3
    linarith)
  set F : (Option d →₀ ℕ) → ℂ := fun m => ((h.coeff m : ℤ) : ℂ) * (z ^ m none * ∏ i, y i ^ m (some i)) with hF
  have w400209 : MvPolynomial.eval (fun i => Option.elim i z y) (w965520 h) = ∑ m ∈ S, F m := by
    rw [w475045]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hF, Fintype.prod_option]
    simp
  have w757178 : MvPolynomial.eval y (w965520 J) = ∑ m ∈ S0, ((h.coeff m : ℤ) : ℂ) * ∏ i, y i ^ m (some i) := by
    rw [w513829, w965520, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.map_monomial, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [w680286]
  have hsplit := (Finset.sum_filter_add_sum_filter_not S (fun m => m none = w450000) F).symm
  set T := ∑ m ∈ S.filter (fun m => ¬ m none = w450000), F m with hT
  have hE : MvPolynomial.eval (fun i => Option.elim i z y) (w965520 h) = z ^ w450000 * MvPolynomial.eval y (w965520 J) + T := by
    rw [w400209, hsplit, w757178, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [hF]
    rw [(Finset.mem_filter.1 hm).2]
    ring
  set B : ℝ := Real.exp X ^ N with hB
  have hB1 : 1 ≤ B := one_le_pow₀ (Real.one_le_exp (by linarith))
  have hT : ‖T‖ ≤ ‖z‖ ^ (w450000 + 1) * B * Real.exp X := by
    rw [hT]
    refine (norm_sum_le _ _).trans ?_
    have k : ∀ m ∈ S.filter (fun m => ¬ m none = w450000), ‖F m‖ ≤ |((h.coeff m : ℤ) : ℝ)| * (‖z‖ ^ (w450000 + 1) * B) := by
      intro m hm
      obtain ⟨w351207, w713276⟩ := Finset.mem_filter.1 hm
      have w112245 : w450000 ≤ m none := Finset.inf'_le _ w351207
      have hgt : w450000 + 1 ≤ m none := by omega
      rw [hF, norm_mul, norm_mul, norm_pow, norm_prod, Complex.norm_intCast]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) w922698 hgt) ?_ (by positivity) (by positivity)
      calc ∏ i, ‖y i ^ m (some i)‖ = ∏ i, ‖y i‖ ^ m (some i) := by simp [norm_pow]
        _ ≤ ∏ i, Real.exp X ^ m (some i) := by
          gcongr with i
          exact hyb i
        _ = Real.exp X ^ ∑ i, m (some i) := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ B := pow_le_pow_right₀ (Real.one_le_exp (by linarith)) (w258830 m w351207)
    refine (Finset.sum_le_sum k).trans ?_
    rw [← Finset.sum_mul]
    have w475049 : ∑ m ∈ S.filter (fun m => ¬ m none = w450000), |((h.coeff m : ℤ) : ℝ)| ≤ Real.exp X :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans hsum
    calc (∑ m ∈ S.filter (fun m => ¬ m none = w450000), |((h.coeff m : ℤ) : ℝ)|) * (‖z‖ ^ (w450000 + 1) * B)
        ≤ Real.exp X * (‖z‖ ^ (w450000 + 1) * B) := mul_le_mul_of_nonneg_right w475049 (by positivity)
      _ = ‖z‖ ^ (w450000 + 1) * B * Real.exp X := by ring
  have w740289 : ‖z‖ * B * Real.exp X < 1 / 2 := by
    have w456038 : B ≤ Real.exp (X * X) := by
      rw [hB, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      have : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
      nlinarith
    have w475049 : ‖z‖ * B * Real.exp X ≤ Real.exp (-X ^ 3) * Real.exp (X * X) * Real.exp X :=
      mul_le_mul_of_nonneg_right (mul_le_mul hz w456038 (by positivity) (by positivity)) (by positivity)
    have w303567 : Real.exp (-X ^ 3) * Real.exp (X * X) * Real.exp X ≤ Real.exp (-2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith [sq_nonneg X, mul_nonneg (by linarith : (0 : ℝ) ≤ X - 2) (by positivity : (0 : ℝ) ≤ X ^ 2 + X + 1)]
    have w824431 : Real.exp (-2) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    linarith
  rw [hE]
  intro e
  have w456038 : ‖z ^ w450000 * MvPolynomial.eval y (w965520 J)‖ = ‖T‖ := by
    rw [eq_neg_of_add_eq_zero_left e, norm_neg]
  rw [norm_mul, norm_pow] at w456038
  have w042980 : 0 < ‖z‖ ^ w450000 := pow_pos (norm_pos_iff.2 w333658) _
  have w475049 : ‖z‖ ^ w450000 * (1 / 2) ≤ ‖z‖ ^ w450000 * ‖MvPolynomial.eval y (w965520 J)‖ :=
    mul_le_mul_of_nonneg_left w911215 w042980.le
  have w303567 : ‖z‖ ^ (w450000 + 1) * B * Real.exp X = ‖z‖ ^ w450000 * (‖z‖ * B * Real.exp X) := by ring
  have w824431 : ‖z‖ ^ w450000 * (‖z‖ * B * Real.exp X) < ‖z‖ ^ w450000 * (1 / 2) := mul_lt_mul_of_pos_left w740289 w042980
  linarith


end w262270

theorem w762713 : w241819 := fun d _ h X hX hS h0 => w262270.w636460 h X hX hS h0

end w810138.w527224
