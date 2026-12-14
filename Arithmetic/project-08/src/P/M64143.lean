module
public import P.M70680

@[expose] public section

noncomputable section

namespace w387988.w295499.w758501

open NumberField Height IsDedekindDomain Real w387988.w113691

variable {K : Type} [Field K] [NumberField K]

lemma w227386 {M : ℕ} [NeZero M] (hM : 3 ≤ M) (k : Fin M) :
    k ≠ k + 1 ∧ k ≠ k + 2 ∧ k + 1 ≠ k + 2 := by
  have h1 : ((1 : Fin M) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (show 1 < M by omega)]
  have h2 : ((2 : Fin M) : ℕ) = 2 := by simp [Nat.mod_eq_of_lt (show 2 < M by omega)]
  have hk := k.isLt
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
  · have := congrArg Fin.val h
    simp only [Fin.val_add_eq_ite, h1, h2] at this
    split_ifs at this <;> omega

private lemma w305895 (Q : HeightOneSpectrum (𝓞 K)) :
    (1 : ℝ) < Ideal.absNorm Q.asIdeal := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm Q

private lemma w492118 (Q : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0) :
    FinitePlace.mk Q y = (Ideal.absNorm Q.asIdeal : ℝ) ^ WithZero.log (Q.valuation K y) := by
  have h0 : Q.valuation K y ≠ 0 := by simpa using hy
  have hn : Q.valuation K y = WithZero.exp (WithZero.log (Q.valuation K y)) :=
    (WithZero.exp_log h0).symm
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', hn,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, WithZero.log_exp]
  simp [WithZero.exp]

private lemma w311266 (Q : HeightOneSpectrum (𝓞 K)) {y : K}
    (hy : Q.valuation K y = 1) : FinitePlace.mk Q y = 1 := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', hy, map_one, NNReal.coe_one]

private lemma w995672 (Q : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0)
    (h : Q.valuation K y ≠ 1) : FinitePlace.mk Q y ≠ 1 := by
  rw [w492118 Q hy]
  intro h1
  rw [zpow_eq_one_iff_right₀ (by positivity) (w305895 Q).ne'] at h1
  apply h
  rw [← WithZero.exp_log (by simpa using hy : Q.valuation K y ≠ 0), h1, WithZero.exp_zero]

omit [NumberField K] in
lemma w435565 {x a b : K} (ha : x ≠ a) (hb : x ≠ b) :
    (x - a)⁻¹ - (x - b)⁻¹ = (a - b) * (x - a)⁻¹ * (x - b)⁻¹ := by
  have ha' : x - a ≠ 0 := sub_ne_zero.mpr ha
  have hb' : x - b ≠ 0 := sub_ne_zero.mpr hb
  field_simp
  ring

lemma w876016 {ι : Type} [Finite ι] {y : ι → K}
    (hy : y ≠ 0) : (fun v : FinitePlace K ↦ ⨆ i, v (y i)).HasFiniteMulSupport := by
  obtain ⟨i, hi⟩ : ∃ j, y j ≠ 0 := Function.ne_iff.mp hy
  have : Nonempty {j // y j ≠ 0} := ⟨⟨i, hi⟩⟩
  have : Nonempty ι := ⟨i⟩
  have H : (fun v : FinitePlace K ↦ ⨆ j : {j // y j ≠ 0}, v (y j)).HasFiniteMulSupport :=
    Function.HasFiniteMulSupport.iSup fun j ↦ FinitePlace.hasFiniteMulSupport j.2
  convert H using 2 with v
  refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun j ↦ Finite.le_ciSup_of_le j.1 le_rfl)
  rcases eq_or_ne (y j) 0 with h | h
  · rw [h, map_zero]
    exact le_trans (apply_nonneg v (y i))
      (Finite.le_ciSup_of_le (⟨i, hi⟩ : {j // y j ≠ 0}) le_rfl)
  · exact Finite.le_ciSup_of_le (⟨j, h⟩ : {j // y j ≠ 0}) le_rfl

def w313352 {M : ℕ} [NeZero M] (e : Fin M → K) (x : K) (k : Fin M) : Fin 2 → K :=
  ![w393548 e x k - w393548 e x (k + 2), w393548 e x k - w393548 e x (k + 1)]

def w893974 {M : ℕ} (e e' : Fin M → K) (x : K) (Q : HeightOneSpectrum (𝓞 K)) :
    Prop :=
  w319818 e Q ∧ w319818 e' Q ∧ (1 < Q.valuation K x ∨ ∃ a, Q.valuation K (x - e a) < 1)

def w993925 {M : ℕ} (e e' : Fin M → K) (x : K) (Q : HeightOneSpectrum (𝓞 K)) :
    Prop :=
  w319818 e Q ∧ w319818 e' Q ∧ ∃ a, Q.valuation K (x - e a) = WithZero.exp (-1 : ℤ)

def w031990 (p : HeightOneSpectrum (𝓞 K) → Prop) (Q : HeightOneSpectrum (𝓞 K)) : ℝ :=
  {Q | p Q}.mulIndicator (fun Q ↦ (Ideal.absNorm Q.asIdeal : ℝ)) Q

private lemma w006082 {p : HeightOneSpectrum (𝓞 K) → Prop} {Q : HeightOneSpectrum (𝓞 K)}
    (h : p Q) : w031990 p Q = Ideal.absNorm Q.asIdeal :=
  Set.mulIndicator_of_mem (s := {Q | p Q}) h _

private lemma w329439 {p : HeightOneSpectrum (𝓞 K) → Prop}
    {Q : HeightOneSpectrum (𝓞 K)} (h : ¬ p Q) : w031990 p Q = 1 :=
  Set.mulIndicator_of_notMem (s := {Q | p Q}) h _

lemma w250387 (p : HeightOneSpectrum (𝓞 K) → Prop)
    (Q : HeightOneSpectrum (𝓞 K)) : 1 ≤ w031990 p Q := by
  by_cases h : p Q
  · rw [w006082 h]
    exact (w305895 Q).le
  · rw [w329439 h]

lemma w122857 (p : HeightOneSpectrum (𝓞 K) → Prop) :
    (∑ᶠ (Q : HeightOneSpectrum (𝓞 K)) (_ : p Q), log (Ideal.absNorm Q.asIdeal)) =
      log (∏ᶠ v : FinitePlace K, w031990 p (FinitePlace.maximalIdeal v)) := by
  classical
  rw [log_finprod fun v ↦ zero_lt_one.trans_le (w250387 p _),
    ← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  refine finsum_congr fun Q ↦ ?_
  rw [finsum_eq_if]
  have hQ : FinitePlace.maximalIdeal (FinitePlace.equivHeightOneSpectrum.symm Q) = Q :=
    FinitePlace.maximalIdeal_mk Q
  rw [hQ]
  by_cases h : p Q
  · simp only [h, ↓reduceIte, w006082 h]
  · simp only [h, ↓reduceIte, w329439 h, log_one]

lemma w883939 {M : ℕ} {e : Fin M → K} {x : K}
    (hx : ∀ a, x ≠ e a) (p : HeightOneSpectrum (𝓞 K) → Prop)
    (hp : ∀ Q, p Q → ∃ a, Q.valuation K (x - e a) ≠ 1) :
    (fun v : FinitePlace K ↦ w031990 p (FinitePlace.maximalIdeal v)).HasFiniteMulSupport := by
  refine (Set.finite_iUnion fun a ↦
    FinitePlace.hasFiniteMulSupport (sub_ne_zero.mpr (hx a))).subset fun v w573381 ↦ ?_
  have h : p (FinitePlace.maximalIdeal v) := by
    by_contra h
    exact w573381 (w329439 h)
  obtain ⟨a, ha⟩ := hp _ h
  have w713276 := w995672 _ (sub_ne_zero.mpr (hx a)) ha
  rw [FinitePlace.mk_maximalIdeal] at w713276
  exact Set.mem_iUnion.mpr ⟨a, w713276⟩

omit [NumberField K] in
lemma w834720 {M : ℕ} [NeZero M] (e : Fin M → K) (x : K)
    (v : InfinitePlace K) (k : Fin M) :
    ⨆ j, v (w313352 e x k j) ≤ 2 * ⨆ a, v (w393548 e x a) := by
  have hsub : ∀ a b, v (w393548 e x a - w393548 e x b) ≤
      2 * ⨆ a, v (w393548 e x a) := by
    intro a b
    have h1 : v (w393548 e x a) ≤ ⨆ a, v (w393548 e x a) :=
      Finite.le_ciSup_of_le a le_rfl
    have h2 : v (w393548 e x b) ≤ ⨆ a, v (w393548 e x a) :=
      Finite.le_ciSup_of_le b le_rfl
    have h3 : v (w393548 e x a - w393548 e x b) ≤
        v (w393548 e x a) + v (w393548 e x b) := by
      rw [InfinitePlace.coe_apply, InfinitePlace.coe_apply, InfinitePlace.coe_apply]
      have h := v.1.sub_le (w393548 e x a) 0 (w393548 e x b)
      rwa [sub_zero, zero_sub, AbsoluteValue.map_neg] at h
    linarith
  refine ciSup_le fun j ↦ ?_
  fin_cases j
  · exact hsub _ _
  · exact hsub _ _

private lemma w224515 {M : ℕ} [NeZero M] (e : Fin M → K) (x : K)
    (v : FinitePlace K) (k : Fin M) :
    ⨆ j, v (w313352 e x k j) ≤ max (v (w393548 e x k))
      (max (v (w393548 e x (k + 1))) (v (w393548 e x (k + 2)))) := by
  have hsub : ∀ y z : K, v (y - z) ≤ max (v y) (v z) := fun y z ↦ by
    rw [sub_eq_add_neg]
    simpa using v.add_le y (-z)
  refine ciSup_le fun j ↦ ?_
  fin_cases j
  · exact (hsub _ _).trans (max_le_max le_rfl (le_max_right _ _))
  · exact (hsub _ _).trans (max_le_max le_rfl (le_max_left _ _))


private lemma w577945 {M : ℕ} {e : Fin M → K} {x : K} (hx : ∀ a, x ≠ e a)
    (Q : HeightOneSpectrum (𝓞 K)) (w926297 : w319818 e Q) (w937357 : 1 < Q.valuation K x)
    (a : Fin M) : FinitePlace.mk Q (w393548 e x a) * Ideal.absNorm Q.asIdeal ≤ 1 := by
  have w107972 : Q.valuation K (x - e a) = Q.valuation K x :=
    Valuation.map_sub_eq_of_lt_left _ (by rw [(w926297 a).1]; exact w937357)
  have hn : 0 < WithZero.log (Q.valuation K (x - e a)) := by
    rw [w107972, WithZero.lt_log_iff_exp_lt (zero_lt_one.trans w937357).ne', WithZero.exp_zero]
    exact w937357
  have hN : (Ideal.absNorm Q.asIdeal : ℝ) ≠ 0 := (zero_lt_one.trans (w305895 Q)).ne'
  change FinitePlace.mk Q (x - e a)⁻¹ * _ ≤ 1
  rw [map_inv₀, w492118 Q (sub_ne_zero.mpr (hx a)), ← zpow_neg, ← zpow_add_one₀ hN]
  exact zpow_le_one_of_nonpos₀ (w305895 Q).le (by omega)

private lemma w335378 {M : ℕ} {e : Fin M → K} {x : K} (hx : ∀ a, x ≠ e a)
    (Q : HeightOneSpectrum (𝓞 K)) (w926297 : w319818 e Q) {a c : Fin M} (hac : a ≠ c) :
    FinitePlace.mk Q (w393548 e x a - w393548 e x c) =
      FinitePlace.mk Q (w393548 e x a) * FinitePlace.mk Q (w393548 e x c) := by
  rw [show w393548 e x a - w393548 e x c =
      (e a - e c) * w393548 e x a * w393548 e x c from w435565 (hx a) (hx c),
    map_mul, map_mul, w311266 Q ((w926297 a).2 c hac), one_mul]

private lemma w783669 {M : ℕ} [NeZero M] (hM : 3 ≤ M) {e : Fin M → K}
    {x : K} (hx : ∀ a, x ≠ e a) (Q : HeightOneSpectrum (𝓞 K)) (w926297 : w319818 e Q)
    (w937357 : 1 < Q.valuation K x) (k : Fin M) :
    (⨆ j, FinitePlace.mk Q (w313352 e x k j)) * Ideal.absNorm Q.asIdeal ≤
      ⨆ a, FinitePlace.mk Q (w393548 e x a) := by
  have hbound : ∀ c, k ≠ c → FinitePlace.mk Q (w393548 e x k - w393548 e x c) *
      Ideal.absNorm Q.asIdeal ≤ ⨆ a, FinitePlace.mk Q (w393548 e x a) := by
    intro c hc
    rw [w335378 hx Q w926297 hc, mul_assoc]
    calc _ ≤ FinitePlace.mk Q (w393548 e x k) * 1 :=
          mul_le_mul_of_nonneg_left (w577945 hx Q w926297 w937357 c)
            (apply_nonneg _ _)
      _ ≤ _ := by rw [mul_one]; exact Finite.le_ciSup_of_le k le_rfl
  obtain ⟨w578897, w053627, -⟩ := w227386 hM k
  rw [Real.iSup_mul_of_nonneg (Nat.cast_nonneg _)]
  refine ciSup_le fun j ↦ ?_
  fin_cases j
  · exact hbound _ w053627
  · exact hbound _ w578897

private lemma w460099 {M : ℕ} [NeZero M] {e : Fin M → K} {x : K}
    (hx : ∀ a, x ≠ e a) (Q : HeightOneSpectrum (𝓞 K)) (w926297 : w319818 e Q) {i : Fin M}
    (hi : Q.valuation K (x - e i) < 1) :
    (∀ a, FinitePlace.mk Q (w393548 e x a) ≤ FinitePlace.mk Q (w393548 e x i)) ∧
      ∏ k, ⨆ j, FinitePlace.mk Q (w313352 e x k j) ≤
        FinitePlace.mk Q (w393548 e x i) ^ 3 := by
  classical
  set R := FinitePlace.mk Q (w393548 e x i)
  have w313712 : ∀ a, a ≠ i → FinitePlace.mk Q (w393548 e x a) = 1 := by
    intro a ha
    have w107972 : Q.valuation K (x - e a) = 1 := by
      rw [show x - e a = (e i - e a) + (x - e i) by ring,
        Valuation.map_add_eq_of_lt_left _ (by rw [(w926297 i).2 a (Ne.symm ha)]; exact hi),
        (w926297 i).2 a (Ne.symm ha)]
    change FinitePlace.mk Q (x - e a)⁻¹ = 1
    rw [map_inv₀, w311266 Q w107972, inv_one]
  have hR : 1 ≤ R := by
    have hlt : FinitePlace.mk Q (x - e i) < 1 := by
      rw [w492118 Q (sub_ne_zero.mpr (hx i))]
      refine zpow_lt_one_of_neg₀ (w305895 Q) ?_
      rw [WithZero.log_lt_iff_lt_exp (by simpa using sub_ne_zero.mpr (hx i)), WithZero.exp_zero]
      exact hi
    change 1 ≤ FinitePlace.mk Q (x - e i)⁻¹
    rw [map_inv₀]
    exact one_le_inv₀ (FinitePlace.pos_iff.mpr (sub_ne_zero.mpr (hx i))) |>.mpr hlt.le
  have hle : ∀ a, FinitePlace.mk Q (w393548 e x a) ≤ R := fun a ↦ by
    rcases eq_or_ne a i with rfl | ha
    · exact le_rfl
    · rw [w313712 a ha]
      exact hR
  refine ⟨hle, ?_⟩
  set T : Finset (Fin M) := {i, i - 1, i - 2}
  calc ∏ k, ⨆ j, FinitePlace.mk Q (w313352 e x k j) ≤ ∏ k, if k ∈ T then R else 1 := by
        refine Finset.prod_le_prod₀ (fun k _ ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
          fun k _ ↦ (w224515 e x _ k).trans ?_
        split_ifs with hk
        · exact max_le (hle _) (max_le (hle _) (hle _))
        · simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          obtain ⟨h0, h1, h2⟩ := hk
          rw [w313712 k h0, w313712 (k + 1) fun h ↦ h1 (eq_sub_of_add_eq h),
            w313712 (k + 2) fun h ↦ h2 (eq_sub_of_add_eq h), max_self, max_self]
    _ = R ^ T.card := by rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    _ ≤ R ^ 3 := pow_le_pow_right₀ hR Finset.card_le_three


lemma w274338 {M : ℕ} [NeZero M] (hM : 6 ≤ M)
    {e e' : Fin M → K} {x : K} (hx : ∀ a, x ≠ e a) (Q : HeightOneSpectrum (𝓞 K)) :
    (∏ k, ⨆ j, FinitePlace.mk Q (w313352 e x k j)) * w031990 (w893974 e e' x) Q ^ M ≤
      (⨆ a, FinitePlace.mk Q (w393548 e x a)) ^ M *
        w031990 (w993925 e e' x) Q ^ 3 := by
  set w592866 := ⨆ a, FinitePlace.mk Q (w393548 e x a)
  set N : ℝ := (Ideal.absNorm Q.asIdeal : ℝ)
  have hN : 1 < N := w305895 Q
  have w443210 : ∀ k, 0 ≤ ⨆ j, FinitePlace.mk Q (w313352 e x k j) :=
    fun k ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _
  have w371177 : 0 ≤ w592866 := Real.iSup_nonneg fun _ ↦ apply_nonneg _ _
  have hle : ∀ a, FinitePlace.mk Q (w393548 e x a) ≤ w592866 :=
    fun a ↦ Finite.le_ciSup_of_le a le_rfl
  have hS : w592866 ^ M ≤ w592866 ^ M * w031990 (w993925 e e' x) Q ^ 3 :=
    le_mul_of_one_le_right (pow_nonneg w371177 _) (one_le_pow₀ (w250387 _ _))
  by_cases hG : w893974 e e' x Q
  swap
  · rw [w329439 hG, one_pow, mul_one]
    refine le_trans ?_ hS
    calc ∏ k, ⨆ j, FinitePlace.mk Q (w313352 e x k j) ≤ ∏ _k : Fin M, w592866 :=
          Finset.prod_le_prod₀ (fun k _ ↦ w443210 k) fun k _ ↦ (w224515 e x _ k).trans
            (max_le (hle _) (max_le (hle _) (hle _)))
      _ = w592866 ^ M := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [w006082 hG]
  obtain ⟨w926297, w897748, w937357 | ⟨i, hi⟩⟩ := hG
  · refine le_trans ?_ hS
    calc (∏ k, ⨆ j, FinitePlace.mk Q (w313352 e x k j)) * N ^ M =
          ∏ k, (⨆ j, FinitePlace.mk Q (w313352 e x k j)) * N := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ _k : Fin M, w592866 :=
          Finset.prod_le_prod₀ (fun k _ ↦ mul_nonneg (w443210 k) (by positivity)) fun k _ ↦
            w783669 (by omega) hx Q w926297 w937357 k
      _ = w592866 ^ M := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨w384496, w728137⟩ := w460099 hx Q w926297 hi
  set R := FinitePlace.mk Q (w393548 e x i)
  have h0 : Q.valuation K (x - e i) ≠ 0 := by simpa using sub_ne_zero.mpr (hx i)
  set n := WithZero.log (Q.valuation K (x - e i)) with w910356
  have hn : n < 0 := by
    rw [w910356, WithZero.log_lt_iff_lt_exp h0, WithZero.exp_zero]
    exact hi
  have w201026 : R = N ^ (-n) := by
    change FinitePlace.mk Q (x - e i)⁻¹ = _
    rw [map_inv₀, w492118 Q (sub_ne_zero.mpr (hx i)), zpow_neg]
  have w221876 : 0 ≤ R := apply_nonneg _ _
  have w253493 : R ^ M ≤ w592866 ^ M := pow_le_pow_left₀ w221876 (hle i) M
  have w646408 : (∏ k, ⨆ j, FinitePlace.mk Q (w313352 e x k j)) * N ^ M ≤ R ^ 3 * N ^ M :=
    mul_le_mul_of_nonneg_right w728137 (by positivity)
  by_cases h1 : n = -1
  · have hs : w993925 e e' x Q :=
      ⟨w926297, w897748, i, (WithZero.exp_log h0).symm.trans (congrArg WithZero.exp h1)⟩
    have w266954 : R = N := by rw [w201026, h1, neg_neg, zpow_one]
    rw [w006082 hs]
    calc _ ≤ R ^ 3 * N ^ M := w646408
      _ = R ^ M * N ^ 3 := by rw [w266954, mul_comm]
      _ ≤ w592866 ^ M * N ^ 3 := mul_le_mul_of_nonneg_right w253493 (by positivity)
  · have w663731 : N ^ 2 ≤ R := by
      rw [w201026, ← zpow_natCast]
      exact zpow_le_zpow_right₀ hN.le (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 6 := ⟨M - 6, by omega⟩
    refine le_trans ?_ hS
    calc _ ≤ R ^ 3 * N ^ (m + 6) := w646408
      _ ≤ R ^ 3 * (N ^ 2) ^ (m + 3) := by
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN.le (by omega)) (by positivity)
      _ ≤ R ^ 3 * R ^ (m + 3) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) w663731 _) (by positivity)
      _ = R ^ (m + 6) := by ring
      _ ≤ w592866 ^ (m + 6) := w253493

end w387988.w295499.w758501
