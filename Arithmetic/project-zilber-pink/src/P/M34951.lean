import P.M37478

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w926680.w682902
open NumberField InfinitePlace Module
open Fintype (card)

theorem v202846 {ι : Type} [Fintype ι] {E : ι → ι → ℝ} {R b : ℝ} (w669257 : 0 < R) (hd : ∀ i, R + card ι ≤ E i i)
    (ho : ∀ i j, j ≠ i → |E i j| ≤ 1) {a : ι → ℝ} (w277002 : 0 ≤ b) (h : ∀ i, ∑ j, a j * E i j = b) :
    ‖a‖ * R ≤ b ∧ ∀ i, b - card ι * ‖a‖ ≤ a i * E i i := by
  classical
  have k : ∀ i, |a i * E i i - b| ≤ card ι * ‖a‖ := fun i => by
    have := Finset.sum_le_card_nsmul (Finset.univ.erase i) (fun j => |a j * E i j|) ‖a‖ fun j hj => by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (ho i j (Finset.ne_of_mem_erase hj))).trans (norm_le_pi_norm a j)
    rw [← h i, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_add_cancel_left, abs_neg]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (this.trans ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 (Finset.card_le_univ _)) (norm_nonneg a))))
  have p : 0 < R + card ι := by positivity
  have n : ‖a‖ ≤ (b + card ι * ‖a‖) / (R + card ι) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    have a1 := abs_sub_abs_le_abs_sub (a i * E i i) b
    rw [abs_mul, abs_of_pos (p.trans_le (hd i)), abs_of_nonneg w277002] at a1
    rw [le_div_iff₀ p, Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_left (hd i) (abs_nonneg (a i)), k i]
  rw [le_div_iff₀ p] at n
  exact ⟨by linarith, fun i => by linarith [(abs_le.1 (k i)).1]⟩

variable {K : Type} [Field K] [NumberField K]
theorem w424399 (h : 1 < card (InfinitePlace K)) {q : ℕ} (q0 : 0 < q) (R : ℝ) (w : InfinitePlace K) :
    ∃ ε : (𝓞 K)ˣ, (q : 𝓞 K) ∣ ε - 1 ∧ R ≤ w ε ∧ ∀ w' : InfinitePlace K, w' ≠ w → w' ε ≤ 1 := by
  obtain ⟨u, hu⟩ := Units.dirichletUnitTheorem.exists_unit K w
  obtain ⟨w', n⟩ := Fintype.exists_ne_of_one_lt_card h w
  have l : 1 < w u := (Real.log_pos_iff (apply_nonneg _ _)).1 (by_contra fun z => (Finset.sum_neg' (fun v _ =>
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ((eq_or_ne v w).elim (fun e => e ▸ not_lt.1 z) fun e => (hu v e).le))
      ⟨w', Finset.mem_univ _, mul_neg_of_pos_of_neg (Nat.cast_pos.2 mult_pos) (hu w' n)⟩).ne (Units.sum_mult_mul_log u))
  have := Ideal.finiteQuotientOfFreeOfNeBot (Ideal.span {(q : 𝓞 K)}) (mt Ideal.span_singleton_eq_bot.1 (Nat.cast_ne_zero.2 q0.ne'))
  obtain ⟨t, t0, ht⟩ := (isOfFinOrder_of_finite (Units.map (Ideal.Quotient.mk (Ideal.span {(q : 𝓞 K)})).toMonoidHom u)).exists_pow_eq_one
  obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt R (one_lt_pow₀ l t0.ne')
  have e : ∀ v : InfinitePlace K, v ((u ^ t) ^ T : (𝓞 K)ˣ) = (v u ^ t) ^ T := fun v => by
    rw [Units.coe_pow, Units.coe_pow, map_pow, map_pow]
  refine ⟨(u ^ t) ^ T, Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 ?_), (e w).symm ▸ hT.le, fun v n => (e v).trans_le
    (pow_le_one₀ (pow_nonneg (apply_nonneg _ _) _) (pow_le_one₀ (apply_nonneg _ _) ((Real.log_nonpos_iff (apply_nonneg _ _)).1 (hu v n).le)))⟩
  have h1 : Ideal.Quotient.mk (Ideal.span {(q : 𝓞 K)}) u ^ t = 1 := (Units.val_pow_eq_pow_val _ t).symm.trans (congrArg Units.val ht)
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow, map_pow, h1, one_pow, map_one]

theorem v241572 [IsTotallyReal K] (h : 1 < finrank ℚ K) {q P : ℕ} (q0 : 0 < q) (P0 : 0 < P) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ (ε : InfinitePlace K → (𝓞 K)ˣ) (a : InfinitePlace K → ℚ), (∀ w, (q : 𝓞 K) ∣ ε w - 1 ∧ 0 ≤ a w) ∧ ∑ w, (a w : ℝ) ≤ δ ∧
      ∑ w, a w • ((ε w : K) ^ 2) ^ P = 1 ∧ Submodule.span ℚ (Set.range fun w => ((ε w : K) ^ 2) ^ P) = ⊤ := by
  have cd : card (InfinitePlace K) = finrank ℚ K := by
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, IsTotallyReal.finrank]
  have d1 : (1 : ℝ) < card (InfinitePlace K) := by rw [cd]; exact_mod_cast h
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = card (InfinitePlace K) / δ + card (InfinitePlace K) := ⟨_, rfl⟩
  have w575353 : 0 < card (InfinitePlace K) / δ := by positivity
  choose ε e1 e2 w694113 using w424399 (cd ▸ h) q0 (R + card (InfinitePlace K))
  have ev : ∀ (a : InfinitePlace K → ℚ) (w : InfinitePlace K), embedding_of_isReal (IsTotallyReal.isReal w)
      (∑ v, a v • ((ε v : K) ^ 2) ^ P) = ∑ v, (a v : ℝ) * (w (ε v) ^ 2) ^ P := fun a w => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun v _ => by
      rw [map_rat_smul, Rat.smul_def, map_pow, map_pow, ← sq_abs, ← Real.norm_eq_abs, norm_embedding_of_isReal]
  have w293545 := fun (a : InfinitePlace K → ℚ) (b : ℝ) => v202846 (E := fun w v : InfinitePlace K => (w (ε v) ^ 2) ^ P) (R := R) (b := b)
    (a := fun v => (a v : ℝ)) (by linarith) (fun w => (e2 w).trans (by
      rw [← pow_mul]; exact le_self_pow₀ (by linarith [e2 w]) (by omega))) fun w v n => (abs_of_nonneg (by positivity)).trans_le
        (pow_le_one₀ (sq_nonneg _) (pow_le_one₀ (apply_nonneg _ _) (w694113 v w n.symm)))
  have sp := (Fintype.linearIndependent_iff.2 fun a z v => by
    have := (w293545 a 0 le_rfl fun w => (ev a w).symm.trans (by rw [z, map_zero])).1
    exact Rat.cast_eq_zero.1 (congrFun (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left this (by linarith))) v) :
      LinearIndependent ℚ fun w => ((ε w : K) ^ 2) ^ P).span_eq_top_of_card_eq_finrank' cd
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (sp.ge (Submodule.mem_top : (1 : K) ∈ _))
  obtain ⟨w456038, w475049⟩ := w293545 a 1 zero_le_one fun w => (ev a w).symm.trans (by rw [ha, map_one])
  have n0 := norm_nonneg fun v => (a v : ℝ)
  rw [hR, mul_add] at w456038
  refine ⟨ε, a, fun w => ⟨e1 w, Rat.cast_nonneg.1 (nonneg_of_mul_nonneg_left (le_trans (by linarith [mul_nonneg n0 w575353.le]) (w475049 w))
    (pow_pos (pow_pos (by linarith [e2 w]) 2) P))⟩, ?_, ha, sp⟩
  refine (Finset.sum_le_card_nsmul _ _ _ fun v _ => (le_abs_self _).trans (norm_le_pi_norm (fun v => (a v : ℝ)) v)).trans ?_
  rw [Finset.card_univ, nsmul_eq_mul, ← div_le_one δ0, mul_comm, mul_div_assoc]
  linarith [mul_nonneg n0 (zero_le_one.trans d1.le)]

end w581521.w926680.w682902
