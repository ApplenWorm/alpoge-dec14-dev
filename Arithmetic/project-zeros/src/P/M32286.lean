module

public import P.M06661
public import P.M52190
public import P.M07908
public import P.M71805
public import P.M32319
public import P.M04769

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v599355.w594127.w206696
open w883580 w357961 w357961.w080701 w903466 w920300.w771498

theorem w435579 {ce c : ℕ} {B x : ℝ} {sc : w816080} {h η : ℝ} (hS : w920300.w665743.w864537 ce c B x sc h)
    (hh : 0 < h) (hη : 0 < η) (w018422 : η ≤ 1 / 50) {k₁ : ℤ} (hk : 0 ≤ k₁)
    (w578897 : Real.exp (k₁ * η) ≤ sc.T) (hK : (k₁ : ℝ) ≤ sc.T) {c' : ℕ} (hc : 2 * c' + 2 ≤ c) :
    w386538 c' sc (w920300.w502244.w763012.w827927 hh hη w018422 0 k₁) sc.T ∧
      ((w920300.w502244.w763012.w827927 hh hη w018422 0 k₁).β * sc.T) ^ c' ≤ sc.G := by
  have w857782 : 1 ≤ sc.T := by linarith [sc.w487912]
  have w404670 : 0 < sc.T := by linarith
  have hKc : (((k₁ - 0).toNat : ℕ) : ℝ) = (k₁ : ℝ) := by
    have h1 := Int.toNat_of_nonneg (sub_nonneg.2 hk)
    rw [sub_zero] at h1 ⊢
    exact_mod_cast h1
  have hβ : (w920300.w502244.w763012.w827927 hh hη w018422 0 k₁).β = h := by
    show h * Real.exp (((0 : ℤ) : ℝ) * η) = h
    simp
  have w646872 : 1 ≤ h := le_trans (one_le_pow₀ w857782) hS.w712866
  have w306346 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w646872 w857782
  have hcc : c' ≤ c := by omega
  have w462571 : (h * sc.T) ^ c' ≤ (h * sc.T) ^ c := pow_le_pow_right₀ w306346 hcc
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hS.w537392, ?_, hS.w272391⟩, ?_⟩
  · show (((k₁ - 0).toNat : ℕ) : ℝ) ≤ sc.T
    rw [hKc]
    exact hK
  · show Real.exp ((((k₁ - 0).toNat : ℕ) : ℝ) * η) ≤ sc.T
    rw [hKc]
    exact w578897
  · rw [hβ]
    exact (pow_le_pow_right₀ w857782 hcc).trans hS.w712866
  · rw [hβ]
    exact w462571.trans hS.w406919
  · rw [hβ]
    exact w462571.trans hS.w659948
  · intro P hP
    obtain ⟨hl, hr⟩ := hS.thin P hP
    refine ⟨hl, hr.trans ?_⟩
    have : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 hcc)
    gcongr
  · rw [hβ]
    exact w462571.trans hS.w919198

theorem w199656 {sc : w816080} {η : ℝ} (hη : 0 < η) (w018422 : η ≤ 1 / 50) (w704184 : η⁻¹ ≤ sc.T - 1) :
    0 ≤ w355499 η ∧ ((w355499 η : ℤ) : ℝ) ≤ sc.T ∧ Real.exp ((w355499 η : ℝ) * η) ≤ 5 * (1 - 1 / sc.T) ∧
      Real.exp ((w355499 η : ℝ) * η) ≤ sc.T := by
  have hT := sc.w487912
  have hl : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have w667311 : Real.log 1.8 < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
  have hlt := Real.log_two_lt_d9
  have hgt := Real.log_two_gt_d9
  have hc := Int.ceil_lt_add_one (Real.log 1.8 / η)
  have hc0 : (0 : ℝ) ≤ Real.log 1.8 / η := div_nonneg hl.le hη.le
  have hw : (w355499 η : ℝ) < Real.log 1.8 / η + 1 := hc
  have hw0 : 0 ≤ w355499 η := by
    unfold w355499
    exact Int.ceil_nonneg hc0
  have w157548 : Real.log 1.8 / η ≤ η⁻¹ := by
    rw [div_eq_mul_inv]
    have : Real.log 1.8 ≤ 1 := by linarith
    nlinarith [inv_pos.2 hη]
  have w728137 : (w355499 η : ℝ) * η ≤ Real.log 1.8 + 1 / 50 := by
    have e1 : (w355499 η : ℝ) * η ≤ (Real.log 1.8 / η + 1) * η := mul_le_mul_of_nonneg_right hw.le hη.le
    have e2 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    linarith
  have w354342 : Real.exp ((w355499 η : ℝ) * η) ≤ 1.8 * 2 := by
    calc Real.exp ((w355499 η : ℝ) * η) ≤ Real.exp (Real.log 1.8 + Real.log 2) :=
          Real.exp_le_exp.2 (by linarith)
      _ = 1.8 * 2 := by
          rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
  have hinv : 1 / sc.T ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  refine ⟨hw0, by linarith, by linarith, by linarith⟩

theorem w907208 (hH : w416668) : ∃ w591178 : ℕ, ∀ ce : ℕ, w591178 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (B x : ℝ) (w : w883580.w178017) (sc : w816080) (h η : ℝ) (m : ℕ) (P : w189047),
    w920300.w665743.w864537 ce c B x sc h → 0 < η → η ≤ 1 / 50 → η⁻¹ ≤ sc.T - 1 → m ≤ sc.n → P.v364617 m 0 (w355499 η) →
    (∀ (Q : ℕ) [NeZero Q], sc.Y ^ sc.n * (h * sc.T) ^ c ≤ Q → Real.log Q ≤ sc.T →
        Nonempty (w.w514595 sc Q (P.w321324 h η))) ∧
      ∀ (q : ℕ) [NeZero q], (5 : ℝ) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 →
        ∃ ζ : w920300.w551197 w sc q (P.w321324 h η), w920300.w648824.w464626 ζ := by
  obtain ⟨w591178, hC⟩ := w920300.v476208.w991620 hH
  refine ⟨w591178, fun ce hce => ?_⟩
  obtain ⟨cF, hF⟩ := w920300.w502244.w763012.w244194 hH ce
  refine ⟨2 * (cF + w591178) + 2, fun c hc => ?_⟩
  intro B x w sc h η m P hS hη w018422 w704184 hm hP
  have w857782 : 1 ≤ sc.T := by linarith [sc.w487912]
  have w404670 : 0 < sc.T := by linarith
  have hh : 0 < h := lt_of_lt_of_le (pow_pos w404670 c) hS.w712866
  have w646872 : 1 ≤ h := le_trans (one_le_pow₀ w857782) hS.w712866
  have w306346 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w646872 w857782
  obtain ⟨hw0, w738511, w329988, w415328⟩ := w199656 (sc := sc) hη w018422 w704184
  obtain ⟨w143720, w927910⟩ := w435579 hS hh hη w018422 hw0 w415328 w738511 (c' := cF) (by omega)
  obtain ⟨w506240, w094850⟩ := w435579 hS hh hη w018422 hw0 w415328 w738511 (c' := w591178) (by omega)
  have hβ : (w920300.w502244.w763012.w827927 hh hη w018422 0 (w355499 η)).β = h := by
    show h * Real.exp (((0 : ℤ) : ℝ) * η) = h
    simp
  have hτ : (w920300.w502244.w763012.w827927 hh hη w018422 0 (w355499 η)).β⁻¹ ≤ sc.τ := by
    rw [hβ]
    exact hS.w669941
  obtain ⟨hst, w399561, w408410, w054873⟩ := w920300.w502244.w763012.w489515 P hP hh hη w018422
  have w304839 : w849085 sc.n (P.w321324 h η) :=
    ⟨hst.1, hst.2.1, hst.2.2.1, fun j hj => hst.2.2.2 j (hm.trans hj)⟩
  refine ⟨fun Q _ hQ w497336 => ?_, fun q _ hq hlq => ?_⟩
  · refine hF w sc _ w143720 w927910 hS.w314360 hτ (P.w321324 h η) Q w304839 w408410 w399561 ?_ w497336
    rw [hβ]
    refine le_trans ?_ hQ
    have : (h * sc.T) ^ cF ≤ (h * sc.T) ^ c := pow_le_pow_right₀ w306346 (by omega)
    have hY : 0 ≤ sc.Y ^ sc.n := by
      have := hS.w272391
      obtain ⟨w682678, w895930⟩ :=
        Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.w654244]; norm_num)
      have w726002 : sc.lo ≤ sc.Y := ((sc.w694196 w682678 w895930).1).trans (sc.w694196 w682678 w895930).2
      have w971163 : 0 ≤ sc.lo := le_trans (by positivity) hS.w406919
      exact pow_nonneg (w971163.trans w726002) _
    exact mul_le_mul_of_nonneg_left this hY
  · refine hC w sc _ ⟨⟨?_, hτ⟩, w506240⟩ w094850 5 Nat.prime_five (by push_cast; linarith [sc.w487912]) 0
      (w920300.w502244.w763012.w827927 hh hη w018422 0 (w355499 η)).K (by simp) ?_ (P.w321324 h η) m hm hst w399561 w408410 w054873 q
      ?_ (by linarith)
    · rw [hS.w314360]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 hce)
    · show Real.exp ((((w355499 η - 0).toNat : ℕ) : ℝ) * η) ≤ _
      have hKc : (((w355499 η - 0).toNat : ℕ) : ℝ) = (w355499 η : ℝ) := by
        have h1 := Int.toNat_of_nonneg (sub_nonneg.2 hw0)
        rw [sub_zero] at h1 ⊢
        exact_mod_cast h1
      rw [hKc]
      push_cast
      exact w329988
    · refine le_trans ?_ hq
      push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by omega)) (by positivity)

end w920300.v599355.w594127.w206696
