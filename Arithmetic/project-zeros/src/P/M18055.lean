module

public import P.M17872
public import P.M52190
public import P.M23067
public import P.M91135
public import P.M30025
public import P.M61149
public import P.M00865
public import P.M06367
public import P.M41542
public import P.M38190
public import P.M81644
public import P.M50268
public import P.M67128
import P.M26905

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

set_option maxHeartbeats 800000 in
theorem w694170 (hS : w883580.w416668) : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : w561867 Pl w776805 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.w342685 a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {D R o ε S S₁ w480636 : ℝ}
    (hH : v724991 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    w579524 c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    w332475 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    (∀ α, zc + c * Real.log sc.T ≤ Real.log (e.w342685 a q α) ∧ Real.log (q α) ≤ z ∧ Real.log (e.w342685 a q α) ≤ z) →
    1 ≤ z → (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (m : ℝ) ≤ Θ → z ≤ Θ → R / Real.sqrt (Fintype.card σ : ℝ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    v477383.w142918 S S₁ w480636 → w480636 ≤ (sc.T)⁻¹ → R + 600 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → 0 ≤ D →
    D + w107891 sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 10 →
    Real.log S₁ ≤ Θ → 1 ≤ Fintype.card σ → (∀ v v', (a : ℤ) * (ν v - ν v') + 1 ≠ 0) →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 → (k : ℝ) * Θ ^ c * ϖ ≤ 1 →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.w342685 a q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ s : v568754 w sc h η (w716736 A f) q D R o ε,
      ∃ (wi : ℤ) (R' : ℕ), w206157 a ν Hn wi ∧
        (t : ℝ) * (R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5) ≤ R' ∧
        (R' : ℝ) ≤ (t : ℝ) * (R + 200 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 6) ∧
        v542217 (e.w066707 hH.inj wi t R' hH.w117456 s.y) (R + 600 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁)
          (D + w107891 sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S)
          (o + 50 * w480636 + 10 / t) := by
  classical
  obtain ⟨w591178, w706663⟩ := w767491.w838734 hS
  obtain ⟨cN, w047677⟩ := w767491.w892322 hS
  obtain ⟨w473844, w769049⟩ := w767491.w953042
  obtain ⟨w441057, w821411⟩ := w767491.w455049 w473844 w591178 cN
  refine ⟨max (max w591178 cN) (max w441057 1), ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl w776805 _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t D R o ε S S₁ w480636
    hH w556666 w421401 hSup w274091 w908310 hfl w922698 w229801 w394628 w906441 w199998 w772260 hr hδr hRS w247499 hD0 w868476 w582329 hM1 w925635 w116903 w122121 hε0 w316566
    w862079 w636501 w783296 w080981 w721042 s
  set c := max (max w591178 cN) (max w441057 1) with hc
  have w772902 : w591178 ≤ c := le_trans (le_max_left _ _) (le_max_left _ _)
  have w133564 : cN ≤ c := le_trans (le_max_right _ _) (le_max_left _ _)
  have hcU : w441057 ≤ c := le_trans (le_max_left _ _) (le_max_right _ _)
  have hc1 : 1 ≤ c := le_trans (le_max_right _ _) (le_max_right _ _)
  letI : Fintype w776805 := Fintype.ofInjective (fun i => e (Sum.inr i)) (e.injective.comp Sum.inr_injective)
  haveI : Nonempty σ := Fintype.card_pos_iff.mp (by omega)
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hH.w350050.1
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have w857782 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have w154330 : 100 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le w404670]
    refine le_trans ?_ hT
    have h3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    calc Real.exp 100 = Real.exp 1 ^ 100 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 3 ^ 100 := pow_le_pow_left₀ (Real.exp_pos 1).le h3 100
      _ ≤ 10 ^ 100 := pow_le_pow_left₀ (by norm_num) (by norm_num) 100
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have w650868 : 1 ≤ Θ := by linarith [w556666.w943696]
  have w706041 : 1 ≤ sc.T ^ c := one_le_pow₀ w857782
  have w038255 : (1 : ℝ) ≤ t := le_trans w706041 w421401
  have w846707 : (0 : ℝ) < t := by linarith
  have w767044 : 0 ≤ h := by linarith [w556666.w935568]
  have w326079 : lam = k * (t : ℝ) := hH.w193262
  have w809222 : 3 ≤ k := hH.w354613
  have w532320 : 0 < k := by omega
  have w306891 : 16 * h ≤ k * (t : ℝ) := w326079 ▸ hH.w571296
  have w522544 : 0 ≤ w480636 := le_trans (one_div_nonneg.2 (by linarith [hr.w890057])) hr.w458423
  have w848464 : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le (by linarith [hr.w890057])]
    linarith [Real.exp_one_lt_d9, hr.w890057]
  have hS0 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.w414919])
  have w961853 : (0 : ℕ) < k := w532320
  have w220145 : 1 ≤ Hn := by
    have h1 := hH.nodes ⟨0, w961853⟩
    have : (1 : ℝ) ≤ ν ⟨0, w961853⟩ := by exact_mod_cast h1.1
    linarith [h1.2]
  have w787560 : 0 ≤ o₁ sc := by unfold o₁ w648824.v670591; positivity
  have w125717 : o₁ sc ≤ 1 := by
    unfold o₁ w648824.v670591
    exact Real.rpow_le_one_of_one_le_of_nonpos w857782 (neg_nonpos.2 (by positivity))
  have hA1 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.w904357
  have hA2 : (A : ℝ) ≤ 1 := by exact_mod_cast hH.w349825
  have w221372 : 0 ≤ ∑ π, ((w189047.w225257 (f (e.up π))).wt η m k₀ k₁ - (w189047.w225257 (f (e.lo π))).wt η m k₀ k₁) := by
    refine Finset.sum_nonneg fun π _ => sub_nonneg.2 ?_
    unfold w189047.wt
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun w219224 _ => ?_
    have hd : 0 ≤ Real.exp ((w219224 + 1) * η) - Real.exp (w219224 * η) :=
      sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith [hH.w890138]))
    refine mul_le_mul_of_nonneg_right ?_ hd
    have w618899 := (hH.w284285 π w219224).1
    by_cases h1 : j < f (e.lo π) w219224
    · have h2 : j < f (e.up π) w219224 := lt_of_lt_of_le h1 w618899
      simp [w189047.w225257, h1, h2]
    · simp [w189047.w225257, h1]
  have w350689 : 1 ≤ a := hH.w117456.1
  have w783244 : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast w350689)
  have w494859 : 0 ≤ Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ := by positivity
  have w274997 : 0 ≤ w107891 sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t := by
    unfold w107891
    refine add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) w767044) w221372) w783244) ?_
    have w740422 : 0 ≤ lam := by rw [w326079]; positivity
    have : 0 ≤ Real.sqrt (k * lam * h * ϖ) := Real.sqrt_nonneg _
    have w911673 : 0 ≤ sc.T ^ (-(1 / 300 : ℝ)) := by positivity
    have w731313 : 0 ≤ Θ ^ c := by positivity
    have w932457 : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg hH.w890138.le _
    have : 0 ≤ lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) :=
      mul_nonneg w740422 (by positivity)
    positivity
  have w347471 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) hS0
  have w587235 : R ≤ S₁ / 2 := by linarith
  have w182872 : D ≤ S / 10 ^ 10 := by linarith
  have w221876 : 0 ≤ R := by
    obtain ⟨X₁, -, -, hX₁, -⟩ := w945056 (Box q) ∅
    obtain ⟨y', hy', -⟩ := s.rat X₁ hX₁
    exact w357961.w080701.w032032.v479103 hy'.range (w357961.w080701.w280452 _)
  have w492019 : η ≤ 1 / 100 := by
    refine le_trans w556666.w551512 ?_
    have : Θ ^ (-(c : ℝ)) ≤ Θ ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le w650868 (by have w932243 : (1 : ℝ) ≤ c := (by exact_mod_cast hc1); linarith)
    rw [Real.rpow_neg_one] at this
    have : Θ⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith [w556666.w943696])
    linarith
  obtain ⟨X₀, -, -, w640087, -⟩ := w945056 (Box q) ∅
  obtain ⟨D', w479898, w230038, hcmp⟩ := w706663 c w772902 hH w556666 w421401 hSup (fun α => (w636501 α).1) w783296 w080981 w721042
    (fun α => (hfl α).2.1) w906441 w394628 w772260 s X₀ w640087
  obtain ⟨b, R₀, hb1, w457901, w235926, w751564, w156776, hfin⟩ := w821411 c hcU (D := D) w154330 w556666.w943696 w556666.w412723 w556666.w935568 w421401
    hH.w318159 w306891 w809222 hH.w470813 w556666.w835297 w556666.w551512 hH.w144903 hH.w449225 hH.w230822 hH.w788387 w862079 w116903 w122121 w522544 hδr hε0 w316566
    hM1 w229801 w922698 w906441 w394628 w221876 w199998 w848464 w582329 w220145 w772260 w787560 w125717 hA1 hA2 w221372 w350689 hH.w256299
  have hR' : (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + o + 3 * w480636) + 4 ≤ R₀ := by
    have ho' : o ≤ 1 := le_trans w122121 (Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num))
    have w472162 : w480636 ≤ 1 / 10 := le_trans hδr (by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)) hT))
    have hto : (t : ℝ) * (o + 3 * w480636) ≤ (t : ℝ) * (13 / 10) := mul_le_mul_of_nonneg_left (by linarith) w846707.le
    have key : (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + o + 3 * w480636) + 4 =
        (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 5) + ((t : ℝ) * (o + 3 * w480636) + 4 - 5 * t) := by
      ring
    have w754179 : (10 : ℝ) ≤ sc.T :=
      le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)) hT
    have w122504 : (10 : ℝ) ≤ t := le_trans (le_trans w754179 (le_self_pow₀ w857782 (by omega))) w421401
    rw [key]
    linarith
  obtain ⟨w882505, hz, w471141, hDz, w441784, w459568⟩ := w767491.w917861 e w532320 hH.inj w038255 hr (fun α => (hfl α).2.1) w922698 w247499 w587235
    w182872 s.rat hR' X₀ w640087
  obtain ⟨w041845, w018422⟩ := w047677 c w133564 hH w556666 w421401 hSup w274091 w908310 hfl w922698 w229801 w394628 w906441 w199998 w772260 hr hδr w587235 w247499 w182872 w582329 hM1
    w925635 w116903 w122121 hε0 w316566 w636501 w783296 w080981 w721042 s R₀ w235926 w751564 X₀ w640087 w882505 hz w441784
  obtain ⟨w417284, w688451, w626430, w394784⟩ := w767491.w737343 hH w492019
  have w053627 : 2 ≤ k := by omega
  have w729483 : (5 : ℝ) ≤ R₀ := by
    have hX : 0 ≤ R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5 := by linarith [w494859]
    have h1 : (1 : ℝ) * (R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5) ≤
        (t : ℝ) * (R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5) :=
      mul_le_mul_of_nonneg_right w038255 hX
    linarith
  have w488907 : 1 ≤ R₀ := by
    have : (1 : ℝ) ≤ R₀ := by linarith
    exact_mod_cast this
  let F : w403676.w831772 w.A k :=
    { E := w952030 (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hH.inj) w882505 R₀ hz w471141
        (Finset.univ.sup fun v => v232916 (w004295 (ν v)))
        (fun v => Finset.le_sup (f := fun v => v232916 (w004295 (ν v))) (Finset.mem_univ v))
      node := ν
      inj := hH.inj
      w448376 := fun _ => rfl
      w669257 := R₀
      w992836 := w488907
      w282092 := fun _ => rfl
      two_le := w053627 }
  have w042980 : ∀ v, w904492.w110438 (F.E.g v) = ((ν v : ℚ), (1 : ℚ)) := by
    intro v
    show (-(w837720 ℚ (w004295 (ν v)) 0 1), w837720 ℚ (w004295 (ν v)) 0 0) = _
    rw [w052776, w052776]
    simp [w004295]
  have w697104 : 2 ≤ ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := by
    apply Nat.le_floor
    have h2 : ((2 : ℝ) ^ (100 : ℝ)) ^ (1 / 100 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      have h4 : (2 : ℝ) ^ (100 : ℝ) = 2 ^ (100 : ℕ) := by norm_cast
      rw [h4]
      exact le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 100)
        (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 100 ≤ 5000)) hT)
    have h3 : ((2 : ℝ) ^ (100 : ℝ)) ^ (1 / 100 : ℝ) = 2 := by
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h3] at h2
    exact_mod_cast h2
  have w801486 : 0 ≤ w767491.w931092 w591178 Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T := by
    unfold w767491.w931092
    have w845218 := hH.w230822
    have a1 : 0 ≤ (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) * h * t * ϖ :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) w767044) (NNReal.coe_nonneg t)) w845218
    have a2 : 0 ≤ (Fintype.card σ : ℝ) * (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) := by positivity
    have a3 : 0 ≤ (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) ^ 2 * (t : ℝ) ^ 2 / sc.T := div_nonneg (by positivity) w404670.le
    exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)) (by linarith [sq_nonneg h])
  have w714891 : 0 ≤ ((t : ℝ) * (o + 3 * w480636) + 4 + t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
        Real.sqrt (w767491.w931092 w591178 Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) / ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) := by
    have w845218 := hH.w230822
    have w747348 : 0 ≤ (t : ℝ) * (o + 3 * w480636) := mul_nonneg w846707.le (by linarith)
    have w583709 : 0 ≤ (t : ℝ) * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) := by
      have := div_nonneg (by norm_num : (0 : ℝ) ≤ 20) w404670.le
      exact mul_nonneg (mul_nonneg w846707.le (by linarith)) (Real.sqrt_nonneg _)
    have w462446 : 0 ≤ Real.sqrt (w767491.w931092 w591178 Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) / ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
    linarith
  have hdist : ∀ v, dist (F.E.z v) (((⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ≥0))⁻¹ • D'.v565840.v892529 (w904492.w110438 (F.E.g v))) ≤ ((t : ℝ) * (o + 3 * w480636) + 4 + t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
        Real.sqrt (w767491.w931092 w591178 Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) / ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) := by
    intro v
    rw [w042980 v]
    have h0 := dist_triangle (w882505 v) (t • (e.v049779 (ν v) s.y).Y X₀)
      (((⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ≥0))⁻¹ • D'.v565840.v892529 ((ν v : ℚ), (1 : ℚ)))
    have h1 := w441784 v
    have h2 := hcmp v
    show dist (w882505 v) _ ≤ _
    linarith
  have w069535 : 1 ≤ ⌈Hn⌉₊ := by
    have : (1 : ℝ) ≤ (⌈Hn⌉₊ : ℝ) := le_trans w220145 (Nat.le_ceil Hn)
    exact_mod_cast this
  have w720390 : ∀ v, |F.node v| ≤ ((⌈Hn⌉₊ : ℕ) : ℤ) := by
    intro v
    have h1 := hH.nodes v
    have h2 : ((ν v : ℤ) : ℝ) ≤ ((⌈Hn⌉₊ : ℕ) : ℝ) := le_trans h1.2 (Nat.le_ceil Hn)
    show |ν v| ≤ _
    rw [abs_of_nonneg (by linarith [h1.1] : (0 : ℤ) ≤ ν v)]
    exact_mod_cast h2
  obtain ⟨w454046, hw⟩ := w769049 w.A w.d k F a ⌈Hn⌉₊ ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ D' b (w767491.w931092 w591178 Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) ((t : ℝ) * (o + 3 * w480636) + 4 + t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
        Real.sqrt (w767491.w931092 w591178 Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) / ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) w350689 w069535 w720390
    (fun w' v => w925635 w' v) w697104 hb1 (dvd_mul_of_dvd_right w457901 2) (fun v => by rw [w042980 v]; exact w479898 v)
    w714891 w801486 hdist w230038
  have w816854 := w767491.w311264 F (ϱ := (t : ℝ) * (Real.sqrt (v307400.w249205 sc.n (w858600 h η (w716736 A f))) + (ε + 2 * ϖ + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ))) w041845
  have w599326 : ∑ v, w.d.D (w882505 v) ≤ k * t * (D + S₁ ^ 6 * Real.log S) := by
    calc ∑ v, w.d.D (w882505 v) ≤ ∑ _v : Fin k, (t : ℝ) * (D + S₁ ^ 6 * Real.log S) :=
          Finset.sum_le_sum fun v _ => hDz v
      _ = k * t * (D + S₁ ^ 6 * Real.log S) := by simp [Finset.sum_const, Finset.card_univ]; ring
  have w539228 := hfin (∑ v, w.d.D (w882505 v)) F.w931005 (w225675 (F.E.v565840.v892529 ((1 : ℚ), 0))) (v307400.w249205 sc.n (w858600 h η (w716736 A f))) (v307400.w249205 sc.n (w858600 h η (w352927 e h η lam A f)))
    (S₁ ^ 6 * Real.log S) w599326 w816854 (w603083 _) (by rw [← w326079]; exact w018422) w417284 w688451 w626430 (by rw [← w326079]; exact w394784)
  have w666504 : (0 : ℝ) < k * t := mul_pos (by exact_mod_cast w532320) w846707
  have w721472 : w.d.D (F.E.v892529 (((F.v749107 a w454046).1 : ℚ), ((F.v749107 a w454046).2 : ℚ))) / (k * t) ≤
      D + S₁ ^ 6 * Real.log S + w107891 sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t := by
    refine le_trans ((div_le_div_iff_of_pos_right w666504).2 hw) (le_trans w539228 (le_of_eq ?_))
    unfold w107891
    rw [w326079]
    ring
  have hcop : IsCoprime ((a : ℤ) * ν w454046 + 1) (a : ℤ) := ⟨1, -ν w454046, by ring⟩
  have w712771 : ∀ v, w004295 (ν v) 0 0 * ((a : ℤ) * ν w454046 + 1) + w004295 (ν v) 0 1 * (a : ℤ) ≠ 0 := by
    intro v hc
    apply w925635 w454046 v
    simp [w004295] at hc
    linear_combination hc
  have w620752 : (w480057 hH.inj w882505 R₀ hz).v565840.v892529 ((((a : ℤ) * ν w454046 + 1 : ℤ) : ℚ), ((a : ℤ) : ℚ)) =
      F.E.v892529 (((F.v749107 a w454046).1 : ℚ), ((F.v749107 a w454046).2 : ℚ)) :=
    w904492.v999155.w775319 _ (w192740 (w858857 := fun v => w004295 (ν v)) (fun v => w734484 (ν v))
      (w318072 hH.inj) (p := ((a : ℤ) * ν w454046 + 1, (a : ℤ))) hcop w712771 w882505 R₀ hz)
  have w095606 : w318935 ν ((a : ℤ) * ν w454046 + 1, (a : ℤ)) := by
    refine ⟨Int.isCoprime_iff_gcd_eq_one.mp hcop, fun v hc => w925635 w454046 v ?_⟩
    dsimp only at hc
    linear_combination hc
  have w328548 := w459568 ((a : ℤ) * ν w454046 + 1, (a : ℤ)) w095606
  have w797648 : v542217 (w482450 hH.inj ((a : ℤ) * ν w454046 + 1, (a : ℤ)) t R₀ fun v => e.v049779 (ν v) s.y)
      (R + 300 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁)
      (D + S₁ ^ 6 * Real.log S + w107891 sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t) (o + 3 * w480636 + 10 / t) :=
    w975957 w328548 (by linarith [w156776])
      ((congrArg (fun x => w.d.D x / ((k : ℝ) * t)) w620752).trans_le w721472) le_rfl
  have w674138 := w767491.w857552 e hH.w117456 hH.w256299 hH.inj (ν w454046) hr (fun α => (hfl α).2.2) w922698 w247499 hM1
    (by linarith [hRS, hr.w890057]) (by linarith [w868476, w347471, hr.w414919]) w797648
  refine ⟨ν w454046, R₀, ⟨by linarith [(hH.nodes w454046).1], (hH.nodes w454046).2, fun v => w925635 w454046 v⟩, w235926, w751564, ?_⟩
  exact w975957 w674138 (by linarith) (by linarith [w347471]) (by linarith [w522544])

end w920300.w502244
