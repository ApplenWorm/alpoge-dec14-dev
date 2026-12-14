import P.M79516

set_option autoImplicit false
noncomputable section
namespace w581521.w438664.Q
open Filter Topology PowerSeries w581521.w380013
variable {φ ψ : ℂ → ℂ} {S T : ℂ⟦X⟧}

theorem w502178 (h : w169058 φ S) : (∀ᶠ z in 𝓝 (0 : ℂ), φ z = 0) ↔ S = 0 := by
  rw [h.1.hasFPowerSeriesAt.locally_zero_iff, FormalMultilinearSeries.ofScalars_series_eq_zero, funext_iff,
    PowerSeries.ext_iff]
  simp only [h.2, map_zero, Pi.zero_apply]
theorem w399836 (h : w169058 φ S) {m : ℕ} (o : φ =O[𝓝 0] fun z : ℂ => ‖z‖ ^ m) : ∀ n < m, coeff n S = 0 := by
  suffices k : m ≤ analyticOrderAt φ 0 from fun n a => by
    rw [h.2, (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h.1).1 k n a, zero_div]
  by_contra! c
  obtain ⟨k, e⟩ := ENat.ne_top_iff_exists.1 c.ne_top
  obtain ⟨g, a, n, b⟩ := h.1.analyticOrderAt_eq_natCast.1 e.symm
  have := ((o.trans_isLittleO ((Asymptotics.isLittleO_pow_pow (𝕜 := ℂ) (Nat.cast_lt.1 (e.trans_lt c))).norm_left.congr_left
    fun z => norm_pow z m)).tendsto_div_nhds_zero :).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  exact n (tendsto_nhds_unique_of_eventuallyEq (a.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) this
    (((b.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).mono fun z q => by
      simp only [q.1, sub_zero, smul_eq_mul, mul_div_cancel_left₀ _ (pow_ne_zero k q.2)]))
theorem w280119 (c : ℂ) : w169058 (fun _ => c) (C c) := ⟨analyticAt_const, fun n => by
  rw [coeff_C, iteratedDeriv_const]; split_ifs with h <;> simp [h]⟩
theorem w399553 (h : w169058 φ S) (k : w169058 ψ T) : w169058 (φ + ψ) (S + T) := ⟨h.1.add k.1, fun n => by
  rw [map_add, h.2, k.2, iteratedDeriv_add h.1.contDiffAt k.1.contDiffAt, add_div]⟩
theorem w260881 (h : w169058 φ S) (k : w169058 ψ T) : w169058 (φ * ψ) (S * T) := ⟨h.1.mul k.1, fun n => by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j => coeff i S * coeff j T,
    iteratedDeriv_mul h.1.contDiffAt k.1.contDiffAt, Finset.sum_div]
  refine Finset.sum_congr rfl fun i a => ?_
  rw [h.2, k.2, Nat.cast_choose ℂ (Finset.mem_range_succ_iff.1 a)]
  have := (Nat.cast_ne_zero (R := ℂ)).2 n.factorial_ne_zero
  field_simp⟩
theorem w905297 {ι : Type} {P : MvPolynomial ι ℂ} {n : ℕ} (h : P.IsHomogeneous n) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) P = c ^ n * MvPolynomial.eval z P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ m => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← (DFunLike.congr_fun Finsupp.degree_eq_weight_one μ).trans (h (MvPolynomial.mem_support_iff.1 m)), mul_left_comm]
  rfl

variable {p : ℕ} {e : Loc p}
theorem w420102 (a : e.w.V) : e.v.ν a.1 ≤ 1 := (e.w285451 _).1 a.2
theorem w766750 (e : Loc p) : Tendsto (fun j : ℕ => e.v.ν (p ^ j)) atTop (𝓝 0) := by
  simpa only [map_pow, e.v.hp.2] using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 e.v.hp.1.one_lt : (1 : ℝ) < p))
theorem w244142 {ι : Type} [Finite ι] (e : Loc p) (c : ι → ℂ) {r : ℝ} (h : 0 < r) : ∃ j : ℕ, ∀ i, e.v.ν (p ^ j * c i) ≤ r :=
  (eventually_all.2 fun i => by
    simpa only [map_mul] using (((w766750 e).mul_const (e.v.ν (c i))).eventually_le_const (by rwa [zero_mul]))).exists
theorem w977724 (w353206 : w108165) (e : Loc p) (j : ℕ) : ∃ ev : e.w.V⟦X⟧ →ₐ[e.w.V] e.w.V, (ev X).1 = p ^ (j + 1) := by
  obtain ⟨ev, h, -⟩ := (w353206 p e 1).1 (fun _ => p ^ (j + 1)) fun _ => by
    simpa [e.v.hp.2, -inv_pow] using pow_lt_one₀ (by positivity)
      (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 e.v.hp.1.one_lt : (1 : ℝ) < p)) j.succ_ne_zero
  exact ⟨ev.comp (MvPowerSeries.rename fun _ => 0), (congrArg Subtype.val ((congrArg ev (MvPowerSeries.rename_X (fun _ => 0)
    ())).trans (h 0))).trans (by simp)⟩
theorem w558381 (w353206 : w108165) {S : e.w.V⟦X⟧} (h : ∀ ev : e.w.V⟦X⟧ →ₐ[e.w.V] e.w.V, ev X ≠ 0 → ev S = 0) : S = 0 := by
  choose ev k using w977724 w353206 e
  have c : ∀ S : e.w.V⟦X⟧, (∀ ev : e.w.V⟦X⟧ →ₐ[e.w.V] e.w.V, ev X ≠ 0 → ev S = 0) → constantCoeff S = 0 := fun S h =>
    Subtype.ext (e.v.ν.eq_zero.1 ((ge_of_tendsto' ((w766750 e).comp (tendsto_add_atTop_nat 1)) fun j => by
      have := h (ev j) fun z => pow_ne_zero _ (Nat.cast_ne_zero.2 e.v.hp.1.ne_zero) ((k j).symm.trans (congrArg _ z))
      rw [S.eq_X_mul_shift_add_const, map_add, map_mul, show ev j (C _) = _ from (ev j).commutes _,
        add_eq_zero_iff_neg_eq] at this
      exact ((congrArg (e.v.ν ·.1) this.symm).trans ((e.v.ν.map_neg _).trans (map_mul _ _ _))).trans_le
        ((mul_le_of_le_one_right (e.v.ν.nonneg _) (w420102 _)).trans_eq (congrArg _ (k j)))).antisymm (e.v.ν.nonneg _)))
  ext1 n
  induction n generalizing S with
  | zero => exact (coeff_zero_eq_constantCoeff_apply S).trans (c S h)
  | succ n ih => exact (coeff_mk n _).symm.trans (ih fun ev z => (mul_eq_zero.1 (by
      simpa only [c S h, map_zero, add_zero, map_mul, h ev z] using congrArg ev S.eq_X_mul_shift_add_const.symm)).resolve_left z)
theorem rel {ι : Type} (ev : e.w.V⟦X⟧ →ₐ[e.w.V] e.w.V) {f : ι → ℂ → ℂ} {S : ι → e.w.V⟦X⟧}
    (h : ∀ i, w169058 (f i) ((S i).map e.w.V.subtype)) (P : MvPolynomial ι ℂ)
    (z : ∀ᶠ z in 𝓝 (0 : ℂ), MvPolynomial.eval (f · z) P = 0) : MvPolynomial.eval (fun i => (ev (S i)).1) P = 0 := by
  obtain ⟨j, k⟩ := w244142 e (fun μ : P.support => P.coeff μ) one_pos
  obtain ⟨Q, q⟩ : MvPolynomial.C ((p : ℂ) ^ j) * P ∈ Set.range (MvPolynomial.map e.w.V.subtype) :=
    MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun a m => by
      obtain ⟨μ, b, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 m
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at *
      exact ⟨⟨_, (e.w285451 _).2 (k ⟨μ, MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul b)⟩)⟩, rfl⟩
  have t : ∀ Q : MvPolynomial ι e.w.V, w169058 (fun z => MvPolynomial.eval (f · z) (Q.map e.w.V.subtype))
      ((MvPolynomial.aeval S Q).map e.w.V.subtype) ∧ MvPolynomial.eval (fun i => (ev (S i)).1) (Q.map e.w.V.subtype) =
        (ev (MvPolynomial.aeval S Q)).1 := fun Q => by
    induction Q using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.map_C, MvPolynomial.eval_C, MvPolynomial.aeval_C, AlgHom.commutes]
      exact ⟨(congrArg _ (map_C _ a)).mpr (w280119 _), rfl⟩
    | add P Q a b => simp only [map_add, a.2, b.2]; exact ⟨w399553 a.1 b.1, rfl⟩
    | mul_X P i a =>
      simp only [map_mul, a.2, MvPolynomial.map_X, MvPolynomial.eval_X, MvPolynomial.aeval_X]
      exact ⟨w260881 a.1 (h i), rfl⟩
  have u := (t Q).2
  rw [map_injective _ e.w.V.subtype_injective (((w502178 (t Q).1).1 (z.mono fun z a => by
    simp only [q, map_mul, a, mul_zero])).trans (map_zero _).symm), q, map_mul, MvPolynomial.eval_C, map_zero] at u
  exact (mul_eq_zero.1 u).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 e.v.hp.1.ne_zero))

end w581521.w438664.Q
