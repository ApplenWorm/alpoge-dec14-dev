module
public import P.M43139
public import P.M45854
public import P.M96011

@[expose] public section

namespace w387988

open IsDedekindDomain NumberField WeierstrassCurve Module

private lemma w412415 {K : Type} [Field K] (W : WeierstrassCurve K)
    (C : VariableChange K) (x : K) :
    w526547 W ((C.u : K) ^ 2 * x + C.r) = (C.u : K) ^ 6 * w526547 (C • W) x := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [w526547, variableChange_b₂, variableChange_b₄, variableChange_b₆,
    Units.val_inv_eq_inv_val]
  field_simp
  ring

open Classical in
private lemma w249823 {K : Type} [Field K] (W : WeierstrassCurve K)
    (C : VariableChange K) (e : (C • W).toAffine.Point ≃+ W.toAffine.Point)
    (he : ∀ P, P ≠ 0 → (e P).xRep 0 = (C.u : K) ^ 2 * P.xRep 0 + C.r) (p : ℕ)
    (T : (C • W).toAffine.Point) (hT : addOrderOf T = p) :
    w546650 W p (e T) = w546650 (C • W) p T := by
  have w728137 : ∏ k ∈ Finset.Ico 1 p, w526547 W ((k • e T).xRep 0) =
      ((C.u : K) ^ 6) ^ (p - 1) * ∏ k ∈ Finset.Ico 1 p, w526547 (C • W) ((k • T).xRep 0) := by
    rw [← Nat.card_Ico 1 p, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have w602379 : k • T ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by omega) (hT ▸ hk.2)
    rw [← map_nsmul, he _ w602379, w412415]
  rw [w546650, w546650, w728137, variableChange_Δ, Units.val_inv_eq_inv_val]
  have hu : (C.u : K) ^ 12 ≠ 0 := pow_ne_zero _ C.u.ne_zero
  generalize ∏ k ∈ Finset.Ico 1 p, w526547 (C • W) ((k • T).xRep 0) = P
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, inv_pow, inv_pow, div_eq_mul_inv, div_eq_mul_inv,
    mul_inv, inv_inv]
  ring

private lemma w647393 {x : WithZero (Multiplicative ℤ)} {n : ℕ} (hn : n ≠ 0)
    (h : x ^ n ≤ 1) : x ≤ 1 :=
  le_of_not_gt fun hx => (one_lt_pow' hx hn).not_ge h

open Classical in
theorem w465455 {K : Type} [Field K]
    (val : Valuation K (WithZero (Multiplicative ℤ))) (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0)
    (u : K) (hu : u ^ 12 = W.Δ) (hj : val (w420111 W) ≤ 1) (h2 : val (2 : K) = 1)
    (h3 : val (3 : K) = 1) :
    ∃ (W' : WeierstrassCurve K) (φ : W'.toAffine.Point ≃+ W.toAffine.Point),
      w136318 val W' ∧
      (∀ T : W.toAffine.Point, T ≠ 0 → (φ.symm T).xRep 0 = (36 * T.xRep 0 + 3 * W.b₂) / u ^ 2) ∧
      ∀ (p : ℕ) (T : W'.toAffine.Point), p.Prime → 3 ≤ p → addOrderOf T = p →
        w546650 W p (φ T) = w546650 W' p T := by
  have w713276 : ∀ x : K, val x = 1 → x ≠ 0 := fun x hx h0 => by simp [h0] at hx
  have h2' := w713276 2 h2
  have w977972 := w713276 3 h3
  have w911673 : (6 : K) ≠ 0 := by
    have : (6 : K) = 2 * 3 := by norm_num
    rw [this]
    exact mul_ne_zero h2' w977972
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hΔ (by rw [← hu]; ring)
  let C : VariableChange K :=
    ⟨Units.mk0 (u / 6) (div_ne_zero hu0 w911673), -W.b₂ / 12, -W.a₁ / 2,
      -(W.a₃ + -W.b₂ / 12 * W.a₁) / 2⟩
  have w792005 : (C.u : K) = u / 6 := rfl
  have w050874 : C.r = -W.b₂ / 12 := rfl
  have hCs : C.s = -W.a₁ / 2 := rfl
  have w039145 : C.t = -(W.a₃ + -W.b₂ / 12 * W.a₁) / 2 := rfl
  obtain ⟨e, he⟩ := w273512 K W C
  have h12 : (12 : K) ≠ 0 := by
    have : (12 : K) = 2 * 6 := by norm_num
    rw [this]
    exact mul_ne_zero h2' w911673
  have ha₁ : (C • W).a₁ = 0 := by
    rw [variableChange_a₁, hCs]
    apply mul_eq_zero_of_right
    field_simp
    ring
  have ha₂ : (C • W).a₂ = 0 := by
    rw [variableChange_a₂, hCs, w050874]
    apply mul_eq_zero_of_right
    simp only [b₂]
    field_simp
    ring
  have ha₃ : (C • W).a₃ = 0 := by
    rw [variableChange_a₃, w039145, w050874]
    apply mul_eq_zero_of_right
    field_simp
    ring
  have w310665 : (48 : K) ≠ 0 := by
    rw [show (48 : K) = 2 ^ 4 * 3 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h2') w977972
  have w012768 : (864 : K) ≠ 0 := by
    rw [show (864 : K) = 2 ^ 5 * 3 ^ 3 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h2') (pow_ne_zero _ w977972)
  have w932071 : val (-27 : K) = 1 := by
    rw [Valuation.map_neg, show (27 : K) = 3 ^ 3 by norm_num, map_pow, h3, one_pow]
  have w399177 : val (-54 : K) = 1 := by
    rw [Valuation.map_neg, show (54 : K) = 2 * 3 ^ 3 by norm_num, map_mul, map_pow, h2, h3,
      one_pow, one_mul]
  have w191725 : val (1728 : K) = 1 := by
    rw [show (1728 : K) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3, one_pow,
      one_pow, one_mul]
  have hjc : w420111 W = (W.c₄ / u ^ 4) ^ 3 := by
    rw [w420111, ← hu, div_pow, ← pow_mul]
  have w341363 : w420111 W - 1728 = (W.c₆ / u ^ 6) ^ 2 := by
    have hr := W.c_relation
    rw [w420111, ← hu]
    rw [← hu] at hr
    field_simp
    linear_combination -hr
  have w148024 : val (W.c₄ / u ^ 4) ≤ 1 := w647393 (n := 3) (by norm_num) (by
    rw [← map_pow, ← hjc]
    exact hj)
  have w833170 : val (W.c₆ / u ^ 6) ≤ 1 := w647393 (n := 2) (by norm_num) (by
    rw [← map_pow, ← w341363]
    exact (Valuation.map_sub _ _ _).trans (max_le hj w191725.le))
  have w350645 : (C • W).a₄ = -27 * (W.c₄ / u ^ 4) := by
    have hc : (C • W).c₄ = -48 * (C • W).a₄ := by
      simp only [c₄, b₂, b₄, ha₁, ha₂, ha₃]
      ring
    have h : (C • W).a₄ = -(C • W).c₄ / 48 := by
      rw [hc]
      field_simp
    rw [h, variableChange_c₄, Units.val_inv_eq_inv_val, w792005]
    field_simp
    ring
  have w720244 : (C • W).a₆ = -54 * (W.c₆ / u ^ 6) := by
    have hc : (C • W).c₆ = -864 * (C • W).a₆ := by
      simp only [c₆, b₂, b₄, b₆, ha₁, ha₂, ha₃]
      ring
    have h : (C • W).a₆ = -(C • W).c₆ / 864 := by
      rw [hc]
      field_simp
    rw [h, variableChange_c₆, Units.val_inv_eq_inv_val, w792005]
    field_simp
    ring
  have w870431 : (C • W).Δ = 6 ^ 12 := by
    rw [variableChange_Δ, Units.val_inv_eq_inv_val, w792005, ← hu]
    field_simp
  refine ⟨C • W, e, ⟨ha₁, ha₂, ha₃, ?_, ?_, ?_, h2, h3⟩, fun T hT => ?_,
    fun p T _ _ hT => w249823 W C e he p T hT⟩
  · rw [w350645, map_mul, w932071, one_mul]
    exact w148024
  · rw [w720244, map_mul, w399177, one_mul]
    exact w833170
  · rw [w870431, show (6 : K) = 2 * 3 by norm_num, map_pow, map_mul, h2, h3, one_mul, one_pow]
  · have hP : e.symm T ≠ 0 := fun h => hT (by simpa using congrArg e h)
    have h := he _ hP
    rw [AddEquiv.apply_symm_apply, w792005, w050874] at h
    rw [h]
    field_simp
    ring

end w387988
