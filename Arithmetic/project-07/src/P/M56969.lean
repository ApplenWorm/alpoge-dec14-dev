module
public import P.M72242
public import P.M33357

@[expose] public section

namespace w387988

open UpperHalfPlane Complex Real Filter Topology ModularForm
open scoped MatrixGroups Manifold

private noncomputable def w339884 (τ : ℍ) : ℂ :=
  Function.Periodic.qParam 1 τ / discriminant τ

private lemma w877235 (τ : ℍ) : w339884 τ = (∏' n, (1 - eta_q n τ) ^ 24)⁻¹ := by
  have hq : Function.Periodic.qParam 1 (τ : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
  rw [w339884, discriminant_eq_q_prod, div_mul_eq_div_div, div_self hq, one_div]

private lemma w432627 : Tendsto w339884 atImInfty (𝓝 1) := by
  have h := tendsto_atImInfty_tprod_one_sub_eta_q_pow.inv₀ one_ne_zero
  rw [inv_one] at h
  exact h.congr fun τ ↦ (w877235 τ).symm

private lemma w087512 (τ : ℍ) : w339884 ((1 : ℝ) +ᵥ τ) = w339884 τ := by
  have hΔ := SlashInvariantForm.vAdd_apply_of_mem_strictPeriods CuspForm.discriminant τ
    one_mem_strictPeriods_SL
  rw [CuspForm.coe_discriminant] at hΔ
  have hq : Function.Periodic.qParam 1 (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) =
      Function.Periodic.qParam 1 (τ : ℂ) := by
    simp [Function.Periodic.qParam, mul_add, Complex.exp_add, UpperHalfPlane.coe_vadd]
  simp only [w339884, hq, hΔ]

private lemma w513668 : MDiff w339884 := by
  have hq : MDiff (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ)) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact (Function.Periodic.differentiable_qParam (h := 1)).differentiableOn.congr
      fun z hz ↦ by simp [ofComplex_apply_of_im_pos hz]
  exact hq.div (ModularFormClass.holo CuspForm.discriminant) discriminant_ne_zero

private lemma w968488 : AnalyticAt ℂ (cuspFunction 1 w339884) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
    (UpperHalfPlane.periodic_comp_ofComplex w087512) w513668
    (w432627.isBigO_one ℝ)

private lemma w710504 (τ : ℍ) :
    HasSum (fun m ↦ (qExpansion 1 w339884).coeff m * Function.Periodic.qParam 1 τ ^ m)
      (w339884 τ) := by
  simpa using UpperHalfPlane.hasSum_qExpansion one_pos
    (UpperHalfPlane.periodic_comp_ofComplex w087512) w513668
    (w432627.isBigO_one ℝ) τ

private lemma w586262 : AnalyticAt ℂ (cuspFunction 1 discriminant) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL

private lemma w876900 :
    qExpansion 1 w339884 * qExpansion 1 discriminant = PowerSeries.X := by
  rw [← UpperHalfPlane.qExpansion_mul w968488
    w586262]
  have han : AnalyticAt ℂ (cuspFunction 1 (w339884 * discriminant)) 0 := by
    rw [UpperHalfPlane.cuspFunction_mul w968488.continuousAt
      w586262.continuousAt]
    exact w968488.mul w586262
  have hsum : ∀ τ : ℍ, HasSum (fun m ↦ (PowerSeries.X : PowerSeries ℂ).coeff m •
      Function.Periodic.qParam 1 τ ^ m) ((w339884 * discriminant) τ) := by
    intro τ
    have w107972 : (w339884 * discriminant) τ = Function.Periodic.qParam 1 τ := by
      simp only [Pi.mul_apply, w339884]
      field_simp [discriminant_ne_zero τ]
    rw [w107972]
    convert hasSum_single (f := fun m ↦ (PowerSeries.X : PowerSeries ℂ).coeff m •
      Function.Periodic.qParam 1 τ ^ m) 1 fun m hm ↦ by simp [PowerSeries.coeff_X, hm] using 1
    simp
  have h1 := (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos han hsum).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction 1 (w339884 * discriminant))
      (.ofScalars ℂ fun m ↦ (qExpansion 1 (w339884 * discriminant)).coeff m) 0 := by
    simpa [UpperHalfPlane.qExpansion_coeff, div_eq_mul_inv, mul_comm] using han.hasFPowerSeriesAt
  ext m
  simpa using congr_arg (FormalMultilinearSeries.coeff · m) (h2.eq_formalMultilinearSeries h1)

private lemma w530875 : (qExpansion 1 discriminant).coeff 0 = 0 := by
  rw [UpperHalfPlane.qExpansion_coeff_zero one_pos w586262
    (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
      one_mem_strictPeriods_SL)]
  exact discriminant_isZeroAtImInfty.valueAtInfty_eq_zero

private lemma w717509 : ∃ e : PowerSeries ℤ, PowerSeries.constantCoeff e = 1 ∧
    ∀ τ : ℍ, HasSum (fun m ↦ (e.coeff m : ℂ) * Function.Periodic.qParam 1 τ ^ m) (w339884 τ) := by
  choose w833574 w441784 using w638583
  set D : PowerSeries ℤ := PowerSeries.mk fun n ↦ w833574 (n + 1) with hD
  have w110546 : w833574 1 = 1 := by
    have h := discriminant_qExpansion_coeff_one
    rw [w441784] at h
    exact_mod_cast h
  have hD0 : PowerSeries.constantCoeff D = ((1 : ℤˣ) : ℤ) := by simp [hD, w110546]
  set e : PowerSeries ℤ := PowerSeries.invOfUnit D 1 with he
  let φ := PowerSeries.map (Int.castRingHom ℂ)
  have w837531 : qExpansion 1 discriminant = PowerSeries.X * φ D := by
    ext n
    rcases n with _ | n
    · simp [w530875]
    · simp [PowerSeries.coeff_succ_X_mul, φ, hD, w441784]
  have hA : qExpansion 1 w339884 = φ e := by
    have h1 := w876900
    rw [w837531] at h1
    have w860464 : qExpansion 1 w339884 * φ D = 1 :=
      mul_left_cancel₀ PowerSeries.X_ne_zero (by linear_combination h1)
    have h2 : φ e * φ D = 1 := by
      rw [← map_mul, mul_comm, he, PowerSeries.mul_invOfUnit D 1 hD0, map_one]
    have w208071 : φ D ≠ 0 := fun h ↦ by
      have := congrArg (fun p ↦ p.coeff 0) h
      simp [φ, hD, w110546] at this
    exact mul_right_cancel₀ w208071 (w860464.trans h2.symm)
  refine ⟨e, by simp [he], fun τ ↦ ?_⟩
  simpa [hA, φ] using w710504 τ

private lemma w097636 (p : ℕ) (hp : 0 < p) (z : ℂ) :
    Function.Periodic.qParam p z ^ p = Function.Periodic.qParam 1 z := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem w131095 (p : ℕ) (hp : 0 < p) :
    ∃ d : PowerSeries ℤ, PowerSeries.constantCoeff d = 1 ∧
      w166815 p p (fun τ => (ModularForm.discriminant τ)⁻¹)
        (PowerSeries.map (Int.castRingHom ℂ) d) := by
  obtain ⟨e, he0, he⟩ := w717509
  refine ⟨PowerSeries.mk fun n ↦ if p ∣ n then e.coeff (n / p) else 0, by simpa using he0,
    fun τ ↦ ?_⟩
  have hT := w097636 p hp τ
  have hinj : Function.Injective (fun m : ℕ ↦ p * m) := fun a b h ↦
    Nat.eq_of_mul_eq_mul_left hp h
  rw [← hinj.hasSum_iff]
  · convert he τ using 1
    · ext m
      simp [pow_mul, hT, Nat.mul_div_cancel_left _ hp]
    · rw [hT, w339884, div_eq_mul_inv]
  · intro n hn
    have hnd : ¬ p ∣ n := fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩
    simp [hnd]

end w387988
