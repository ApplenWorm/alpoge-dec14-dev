module

public import P.M65327
public import P.M23067
public import P.M59365
public import P.M57808

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.v811615

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

private theorem w915228 {A : w189047} {m : ℕ} {k₀ k₁ : ℤ} (hA : A.v364617 m k₀ k₁) {h η : ℝ} (hh : h ≠ 0)
    (hη : η ≠ 0) (j : ℕ) (μ : ℝ) (hμ : 0 < μ) (w713276 : A.w321324 h η j μ ≠ 0) :
    μ ∈ Set.Icc (|h| * Real.exp (-((|(k₀ : ℝ)| + |(k₁ : ℝ)| + 1) * |η|)))
      (|h| * Real.exp ((|(k₀ : ℝ)| + |(k₁ : ℝ)| + 1) * |η|)) := by
  set K : ℝ := |(k₀ : ℝ)| + |(k₁ : ℝ)| + 1 with hK
  have hne' : A j (⌈Real.log (μ / h) / η⌉ - 1) ≠ 0 := by
    intro h0
    apply w713276
    simp only [w189047.w321324, hμ, ↓reduceIte, h0]
  have hk := hA.2.2.2 j _ hne'
  set x := Real.log (μ / h) / η with hx
  have hc1 : ((⌈x⌉ : ℤ) : ℝ) < x + 1 := Int.ceil_lt_add_one x
  have w009678 : x ≤ ((⌈x⌉ : ℤ) : ℝ) := Int.le_ceil x
  have w532320 : ((k₀ : ℤ) : ℝ) ≤ ((⌈x⌉ - 1 : ℤ) : ℝ) := by exact_mod_cast hk.1
  have w578897 : ((⌈x⌉ - 1 : ℤ) : ℝ) < ((k₁ : ℤ) : ℝ) := by exact_mod_cast hk.2
  push_cast at w532320 w578897
  have hxK : |x| ≤ K := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (k₀ : ℝ), abs_nonneg (k₁ : ℝ)]
    · linarith [le_abs_self (k₁ : ℝ), abs_nonneg (k₀ : ℝ)]
  have w463900 : Real.log (μ / |h|) = x * η := by
    rw [hx, div_mul_cancel₀ _ hη, ← Real.log_abs (μ / h), abs_div, abs_of_pos hμ]
  have hL : |Real.log (μ / |h|)| ≤ K * |η| := by
    rw [w463900, abs_mul]
    exact mul_le_mul_of_nonneg_right hxK (abs_nonneg η)
  rw [abs_le] at hL
  have w767044 : 0 < |h| := abs_pos.mpr hh
  have hy : 0 < μ / |h| := div_pos hμ w767044
  have h1 : Real.exp (-(K * |η|)) ≤ μ / |h| := by
    rw [← Real.le_log_iff_exp_le hy]; exact hL.1
  have h2 : μ / |h| ≤ Real.exp (K * |η|) := by
    rw [← Real.log_le_iff_le_exp hy]; exact hL.2
  constructor
  · rw [le_div_iff₀ w767044] at h1; linarith
  · rw [div_le_iff₀ w767044] at h2; linarith

private theorem w682465 (A : w189047) (h η : ℝ) (j : ℕ) : Measurable (A.w321324 h η j) := by
  unfold w189047.w321324
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact (measurable_of_countable (fun t : ℤ => A j (t - 1))).comp
    ((((Real.measurable_log.comp (measurable_id.div_const h)).div_const η)).ceil)

private theorem w003793 (A : w189047) {h η : ℝ} (hz : h = 0 ∨ η = 0) (j : ℕ) (μ : ℝ) (hμ : 0 < μ) :
    A.w321324 h η j μ = A j (-1) := by
  unfold w189047.w321324
  rw [ite_eq_left_iff.mpr (fun h => absurd hμ h)]
  rcases hz with rfl | rfl <;> simp

private theorem w953162 {A B : w189047} {m : ℕ} {k₀ k₁ : ℤ} (hA : A.v364617 m k₀ k₁) (hB : B.v364617 m k₀ k₁)
    (h η : ℝ) (n : ℕ) : 0 ≤ w648824.w817216 n (A.w321324 h η) (B.w321324 h η) := by
  have w399561 : ∀ (C : w189047), C.v364617 m k₀ k₁ → ∀ j μ, (C.w321324 h η j μ : ℝ) ≤ 1 := by
    intro C hC j μ
    unfold w189047.w321324
    split_ifs
    · exact_mod_cast hC.2.1 j _
    · simp
  have key : ∀ j, 2 * ∫ μ in Set.Ioi (0 : ℝ), (A.w321324 h η j μ : ℝ) * B.w321324 h η j μ / μ ≤
      (∫ μ in Set.Ioi (0 : ℝ), (A.w321324 h η j μ : ℝ) * A.w321324 h η j μ / μ) +
        ∫ μ in Set.Ioi (0 : ℝ), (B.w321324 h η j μ : ℝ) * B.w321324 h η j μ / μ := by
    intro j
    by_cases hz : h = 0 ∨ η = 0
    · have e : ∀ C D : w189047, ∫ μ in Set.Ioi (0 : ℝ), (C.w321324 h η j μ : ℝ) * D.w321324 h η j μ / μ =
          ((C j (-1) : ℝ) * D j (-1)) * ∫ μ in Set.Ioi (0 : ℝ), μ⁻¹ := by
        intro C D
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
        simp only [w003793 C hz j μ hμ, w003793 D hz j μ hμ]
        ring
      rw [e A B, e A A, e B B]
      have hI : 0 ≤ ∫ μ in Set.Ioi (0 : ℝ), μ⁻¹ :=
        setIntegral_nonneg measurableSet_Ioi fun μ hμ => inv_nonneg.mpr (le_of_lt hμ)
      nlinarith [mul_nonneg (sq_nonneg ((A j (-1) : ℝ) - B j (-1))) hI]
    · rw [not_or] at hz
      obtain ⟨hh, hη⟩ := hz
      set a0 : ℝ := |h| * Real.exp (-((|(k₀ : ℝ)| + |(k₁ : ℝ)| + 1) * |η|)) with ha0
      set w277002 : ℝ := |h| * Real.exp ((|(k₀ : ℝ)| + |(k₁ : ℝ)| + 1) * |η|) with w055743
      have w758144 : 0 < a0 := mul_pos (abs_pos.mpr hh) (Real.exp_pos _)
      have hint : ∀ C D : w189047, C.v364617 m k₀ k₁ → D.v364617 m k₀ k₁ →
          IntegrableOn (fun μ => (C.w321324 h η j μ : ℝ) * D.w321324 h η j μ / μ) (Set.Ioi 0) := by
        intro C D hC hD
        have hg : Integrable ((Set.Icc a0 w277002).indicator fun _ => a0⁻¹) (volume.restrict (Set.Ioi (0 : ℝ))) :=
          ((continuousOn_const (c := a0⁻¹)).integrableOn_Icc.integrable_indicator measurableSet_Icc).restrict
        refine hg.mono' ?_ ?_
        · exact ((((w682465 C h η j).coe_nnreal_real).mul
            ((w682465 D h η j).coe_nnreal_real)).div measurable_id).aestronglyMeasurable
        · refine ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ => ?_
          have hμ' : (0 : ℝ) < μ := hμ
          by_cases hc : C.w321324 h η j μ = 0
          · simp only [hc, NNReal.coe_zero, zero_mul, zero_div, norm_zero]
            exact Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr w758144.le) μ
          · have hmem := w915228 hC hh hη j μ hμ' hc
            rw [Set.indicator_of_mem hmem]
            have w621878 : (0 : ℝ) ≤ C.w321324 h η j μ := NNReal.coe_nonneg _
            have hdn : (0 : ℝ) ≤ D.w321324 h η j μ := NNReal.coe_nonneg _
            have hc1 := w399561 C hC j μ
            have w110546 := w399561 D hD j μ
            rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg w621878 hdn) hμ'.le)]
            calc (C.w321324 h η j μ : ℝ) * D.w321324 h η j μ / μ ≤ 1 / μ :=
                  div_le_div_of_nonneg_right (by nlinarith) hμ'.le
              _ ≤ 1 / a0 := one_div_le_one_div_of_le w758144 hmem.1
              _ = a0⁻¹ := one_div a0
      have hAB := hint A B hA hB
      rw [← integral_add (hint A A hA hA) (hint B B hB hB), ← integral_const_mul]
      refine setIntegral_mono_on (hAB.const_mul 2) ((hint A A hA hA).add (hint B B hB hB))
        measurableSet_Ioi fun μ hμ => ?_
      have hμ' : (0 : ℝ) < μ := hμ
      have e : (A.w321324 h η j μ : ℝ) * A.w321324 h η j μ / μ + (B.w321324 h η j μ : ℝ) * B.w321324 h η j μ / μ -
          2 * ((A.w321324 h η j μ : ℝ) * B.w321324 h η j μ / μ) =
          ((A.w321324 h η j μ : ℝ) - B.w321324 h η j μ) ^ 2 / μ := by
        field_simp
        ring
      have : 0 ≤ ((A.w321324 h η j μ : ℝ) - B.w321324 h η j μ) ^ 2 / μ := div_nonneg (sq_nonneg _) hμ'.le
      linarith
  unfold w648824.w817216 w081091
  have hs := Finset.sum_le_sum (s := Finset.range n) fun j _ => key j
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
  linarith

private def w673892 (A B : w189047) : w189047 := (1 / 2 : ℝ≥0) • (A + B)

private theorem w482137 {A B : w189047} {m : ℕ} {k₀ k₁ : ℤ} (hA : A.v364617 m k₀ k₁) (hB : B.v364617 m k₀ k₁) :
    (w673892 A B).v364617 m k₀ k₁ := by
  obtain ⟨hA1, hA2, w427030, w848249⟩ := hA
  obtain ⟨hB1, w347809, w789047, w503436⟩ := hB
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k w713276 => ?_⟩
  · intro i j hij
    simp only [w673892, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (hA1 k hij) (hB1 k hij)) (by positivity)
  · simp only [w673892, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have h1 := hA2 j k
    have h2 := w347809 j k
    calc (1 / 2 : ℝ≥0) * (A j k + B j k) ≤ (1 / 2 : ℝ≥0) * (1 + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = 1 := by norm_num
  · simp [w673892, w427030 j k hj, w789047 j k hj]
  · by_cases ha : A j k = 0
    · have hb : B j k ≠ 0 := by
        intro hb
        apply w713276
        simp [w673892, ha, hb]
      exact w503436 j k hb
    · exact w848249 j k ha

private theorem w673888 (A B : w189047) (h η : ℝ) :
    (w673892 A B).w321324 h η = (1 / 2 : ℝ≥0) • (A.w321324 h η + B.w321324 h η) := by
  funext j μ
  simp only [w189047.w321324, w673892, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem w114238 {T lo U : ℝ} {q : ℕ} (hq : q ≠ 0) (hT : (10 : ℝ) ^ 5000 ≤ T)
    (hlo : lo + 30 * Real.log T ≤ U) (w908310 : Real.log q + 30 * Real.log T ≤ U) :
    ∃ Q : ℕ, Q ≠ 0 ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ lo ≤ Real.log Q ∧ Real.log Q ≤ U := by
  have w857782 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have w404670 : (0 : ℝ) < T := lt_of_lt_of_le one_pos w857782
  have he : Real.exp 1 ≤ T := by
    have : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    have h3 : (3 : ℝ) ≤ 10 ^ 5000 := by
      calc (3 : ℝ) ≤ 10 := by norm_num
        _ = 10 ^ 1 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact (this.le.trans h3).trans hT
  have w154330 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le w404670]; exact he
  have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq
  have w957931 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ w857782
  set X : ℝ := max (Real.exp lo) ((q : ℝ) * T ^ 10) with hX
  have hX1 : 1 ≤ X := le_trans (one_le_mul_of_one_le_of_one_le w094685 w957931) (le_max_right _ _)
  have w966046 : 0 < X := by linarith
  refine ⟨⌈X⌉₊, ?_, ?_, ?_, ?_⟩
  · exact (Nat.ceil_pos.mpr w966046).ne'
  · exact le_trans (le_max_right _ _) (Nat.le_ceil X)
  · calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos lo) (le_max_left _ _)
      _ ≤ Real.log ⌈X⌉₊ := Real.log_le_log w966046 (Nat.le_ceil X)
  · have hc : (⌈X⌉₊ : ℝ) ≤ 2 * X := by
      have := Nat.ceil_lt_add_one w966046.le
      linarith
    have hcpos : (0 : ℝ) < ⌈X⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr w966046
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have w764872 : Real.log X ≤ max lo (Real.log q + 10 * Real.log T) := by
      rcases le_total (Real.exp lo) ((q : ℝ) * T ^ 10) with hm | hm
      · rw [hX, max_eq_right hm, Real.log_mul (by positivity) (by positivity), Real.log_pow]
        push_cast
        exact le_max_right _ _
      · rw [hX, max_eq_left hm, Real.log_exp]
        exact le_max_left _ _
    calc Real.log ⌈X⌉₊ ≤ Real.log (2 * X) := Real.log_le_log hcpos hc
      _ = Real.log 2 + Real.log X := Real.log_mul (by norm_num) w966046.ne'
      _ ≤ U := by
        rcases le_total lo (Real.log q + 10 * Real.log T) with hm | hm
        · rw [max_eq_right hm] at w764872; linarith
        · rw [max_eq_left hm] at w764872; linarith

private theorem w679710 {sc : w816080} (hT : w648824.w841544 sc) :
    Real.sqrt (2 / sc.T + w648824.v670591 sc 2 ^ 2 / 50) ≤ o₁ sc := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  set u : ℝ := o₁ sc with hu
  have hu0 : 0 ≤ u := by rw [hu, o₁, w648824.v670591]; positivity
  have w558977 : w648824.v670591 sc 2 ≤ u := by
    rw [hu, o₁, w648824.v670591, w648824.v670591]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w739633 : 0 ≤ w648824.v670591 sc 2 := by rw [w648824.v670591]; positivity
  have hs : (10 : ℝ) ≤ Real.sqrt sc.T := by
    rw [Real.le_sqrt (by norm_num) w404670.le]
    calc (10 : ℝ) ^ 2 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ sc.T := hT.1
  have hs0 : 0 < Real.sqrt sc.T := by linarith
  have hu2 : (Real.sqrt sc.T)⁻¹ ≤ u ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg w404670.le, hu, o₁, w648824.v670591, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hTs : sc.T = Real.sqrt sc.T * Real.sqrt sc.T := (Real.mul_self_sqrt w404670.le).symm
  have w791868 : 2 / sc.T ≤ u ^ 2 / 2 := by
    rw [hTs, div_le_iff₀ (by positivity)]
    have : 2 ≤ u ^ 2 / 2 * Real.sqrt sc.T * Real.sqrt sc.T := by
      have h1 : 1 ≤ u ^ 2 * Real.sqrt sc.T := by
        rw [inv_le_iff_one_le_mul₀ hs0] at hu2
        linarith [mul_comm (u ^ 2) (Real.sqrt sc.T)]
      nlinarith
    linarith
  have hsq : w648824.v670591 sc 2 ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ w739633 w558977 2
  calc Real.sqrt (2 / sc.T + w648824.v670591 sc 2 ^ 2 / 50) ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u])
    _ = u := Real.sqrt_sq hu0

private theorem w465395 {σ : Type} [Fintype σ] {d : σ → ℝ} {w396367 κ : ℝ} (hd : ∀ α, 0 ≤ d α) (w223204 : 0 ≤ w396367)
    (hκ : 0 ≤ κ) (hs : ∑ α, d α ≤ Fintype.card σ * w396367 ^ 2) :
    Real.sqrt (∑ α, (Real.sqrt (d α) + κ) ^ 2) ≤ (w396367 + κ) * Real.sqrt (Fintype.card σ) := by
  set M : ℝ := (Fintype.card σ : ℝ) with w357003
  have w646646 : 0 ≤ M := Nat.cast_nonneg _
  have hsq : ∀ α, Real.sqrt (d α) ^ 2 = d α := fun α => Real.sq_sqrt (hd α)
  have hcs : (∑ α, Real.sqrt (d α)) ^ 2 ≤ M * ∑ α, d α := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : σ => (1 : ℝ)) (fun α => Real.sqrt (d α))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hsq] at this
    simpa [w357003] using this
  have hS0 : 0 ≤ ∑ α, Real.sqrt (d α) := Finset.sum_nonneg fun α _ => Real.sqrt_nonneg _
  have w703883 : ∑ α, Real.sqrt (d α) ≤ M * w396367 := by
    have h2 : (∑ α, Real.sqrt (d α)) ^ 2 ≤ (M * w396367) ^ 2 := by
      calc (∑ α, Real.sqrt (d α)) ^ 2 ≤ M * ∑ α, d α := hcs
        _ ≤ M * (M * w396367 ^ 2) := mul_le_mul_of_nonneg_left hs w646646
        _ = (M * w396367) ^ 2 := by ring
    nlinarith [h2, hS0, mul_nonneg w646646 w223204]
  have w354342 : ∑ α, (Real.sqrt (d α) + κ) ^ 2 = ∑ α, d α + 2 * κ * ∑ α, Real.sqrt (d α) + M * κ ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, hsq, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, w357003]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun α _ => by ring
  have hle : ∑ α, (Real.sqrt (d α) + κ) ^ 2 ≤ ((w396367 + κ) * Real.sqrt M) ^ 2 := by
    rw [w354342, mul_pow, Real.sq_sqrt w646646]
    nlinarith [mul_le_mul_of_nonneg_left w703883 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hκ)]
  calc Real.sqrt (∑ α, (Real.sqrt (d α) + κ) ^ 2) ≤ Real.sqrt (((w396367 + κ) * Real.sqrt M) ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = (w396367 + κ) * Real.sqrt M := Real.sqrt_sq (mul_nonneg (add_nonneg w223204 hκ) (Real.sqrt_nonneg _))

theorem w065405 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → w189047} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ w480636 : ℝ}
    (P' : σ → w189047) (w396367 : ℝ),
    w648824.w841544 sc → sc.e ≤ (sc.T ^ c)⁻¹ → w332475 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).v364617 m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → v477383.w142918 S S₁ w480636 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    0 ≤ w396367 → (∀ α, (P' α).v364617 m k₀ k₁) →
    ∑ α, w648824.w817216 sc.n (w858600 h η P α) (w858600 h η P' α) ≤ Fintype.card σ * w396367 ^ 2 →
    ∀ s : v568754 w sc h η P q D R o ε,
      ∃ s' : v568754 w sc h η P' q D R o (ε + w396367 + o₁ sc), s'.y = s.y := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ w480636 P' w396367 hT _ hSup hP w100591 _ _ _ _ _ _ _ w908310 w971163 _ _
    hUT w223204 hP' hsum s
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hlo : lo + 30 * Real.log sc.T ≤ U := by
    have h := w971163
    simp only [Nat.cast_zero, zero_add] at h
    exact h
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have hcell : ∀ α, ∃ ζ : w551197 w sc (q α) ((P' α).w321324 h η), w648824.w464626 ζ := fun α =>
    (hSup (P' α) (hP' α)).2 (q α) (w100591 α) (by linarith [w908310 α])
  choose ζ' hζ' using hcell
  have w752278 : ∀ α, w623087 (s.ζ α).tow889322 (ζ' α).tow889322
      (Real.sqrt (w648824.w817216 sc.n (w858600 h η P α) (w858600 h η P' α)) +
        Real.sqrt (2 / sc.T + w648824.v670591 sc 2 ^ 2 / 50)) := by
    intro α X hX
    obtain ⟨Q, w307765, hQq, w824960, w127002⟩ :=
      w114238 (NeZero.ne (q α)) hT.1 hlo (w908310 α)
    have : NeZero Q := ⟨w307765⟩
    have w931402 : Real.log Q ≤ U + 30 * Real.log sc.T := by linarith
    have w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    have hM := hSup (w673892 (P α) (P' α)) (w482137 (hP α) (hP' α))
    rw [w673888] at hM
    obtain ⟨w173335⟩ := (hSup (P α) (hP α)).1 Q w824960 w931402
    obtain ⟨w961230⟩ := (hSup (P' α) (hP' α)).1 Q w824960 w931402
    obtain ⟨w473444⟩ := hM.1 Q w824960 w931402
    obtain ⟨w872185, w124710⟩ := hM.2 (q α) (w100591 α) (by linarith [w908310 α])
    exact w648824.w685879 hQq w869645 hT w173335 w961230 w473444 w124710 (s.good α) (hζ' α) hX
  have hpi := w623087.v361912 (F := fun α => (s.ζ α).tow889322) (F' := fun α => (ζ' α).tow889322) w752278
  have hd : ∀ α, 0 ≤ w648824.w817216 sc.n (w858600 h η P α) (w858600 h η P' α) := fun α =>
    w953162 (hP α) (hP' α) h η sc.n
  have w336326 : 0 ≤ Real.sqrt (2 / sc.T + w648824.v670591 sc 2 ^ 2 / 50) := Real.sqrt_nonneg _
  have hsq := w465395 hd w223204 w336326 hsum
  have hκ := w679710 hT
  refine ⟨{ ζ := ζ', good := hζ', y := s.y, rat := s.rat, w305471 := ?_ }, rfl⟩
  intro X hX
  have h1 := s.w305471 X hX
  have h2 := hpi X hX
  have w646646 : 0 ≤ Real.sqrt (Fintype.card σ) := Real.sqrt_nonneg _
  calc dist (s.y.Y X) ((w889322.v361912 fun α => (ζ' α).tow889322).Y X)
      ≤ dist (s.y.Y X) ((w889322.v361912 fun α => (s.ζ α).tow889322).Y X) +
        dist ((w889322.v361912 fun α => (s.ζ α).tow889322).Y X) ((w889322.v361912 fun α => (ζ' α).tow889322).Y X) :=
        dist_triangle _ _ _
    _ ≤ ε * Real.sqrt (Fintype.card σ) + (w396367 + Real.sqrt (2 / sc.T + w648824.v670591 sc 2 ^ 2 / 50)) *
        Real.sqrt (Fintype.card σ) := add_le_add h1 (h2.trans hsq)
    _ ≤ (ε + w396367 + o₁ sc) * Real.sqrt (Fintype.card σ) := by nlinarith

end w920300.v468098.v811615
