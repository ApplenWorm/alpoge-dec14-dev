import Mathlib
import P.M24072
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace w810138.w468798

private def w232576 (S : Finset ℂ) (ψ : ℂ → ℝ) : Prop :=
  ∀ t0, t0 ∉ S → ∃ r > 0, ∃ 𝓕 : Set (ℂ → ℝ), 𝓕.Finite ∧
    (∀ f ∈ 𝓕, ∀ t ∈ ball t0 r, AnalyticAt ℝ f t ∧ 0 ≤ w183201 f t ∧ f t ≤ ψ t) ∧
    ∀ t ∈ ball t0 r, ∃ f ∈ 𝓕, f t = ψ t

private def w112940 (S : Finset ℂ) (c z : ℂ) : ℝ :=
  ∑ a ∈ S, Real.log ‖z - a‖ - ((S.card : ℝ) + 1) * Real.log ‖z - c‖ + (‖z - c‖ ^ 2)⁻¹

private lemma w791573 {S : Finset ℂ} {ψ : ℂ → ℝ}
    (hloc : w232576 S ψ) {t0 : ℂ} (w846707 : t0 ∉ S) : ContinuousAt ψ t0 := by
  obtain ⟨r, hr, 𝓕, hfin, hbound, w424192⟩ := hloc t0 w846707
  obtain ⟨w085608, w029106, -⟩ := w424192 t0 (mem_ball_self hr)
  have w713276 : hfin.toFinset.Nonempty := ⟨w085608, hfin.mem_toFinset.2 w029106⟩
  have heq : (fun t => hfin.toFinset.sup' w713276 fun f => f t) =ᶠ[𝓝 t0] ψ := by
    filter_upwards [ball_mem_nhds t0 hr] with t ht
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun f hf => (hbound f (hfin.mem_toFinset.1 hf) t ht).2.2
    · obtain ⟨f, hf, hft⟩ := w424192 t ht
      rw [← hft]
      exact Finset.le_sup' (fun g : ℂ → ℝ => g t) (hfin.mem_toFinset.2 hf)
  refine ContinuousAt.congr ?_ heq
  exact ContinuousAt.finset_sup'_apply w713276 fun f hf =>
    (hbound f (hfin.mem_toFinset.1 hf) t0 (mem_ball_self hr)).1.continuousAt

private lemma w658087 (w186895 : w849272) {S : Finset ℂ} {ψ : ℂ → ℝ}
    (hloc : w232576 S ψ) {G : ℂ → ℝ} {z : ℂ} (hz : z ∉ S) (hG : AnalyticAt ℝ G z)
    (w915532 : 0 < w183201 G z) {ε : ℝ} (hε : 0 < ε) : ¬ IsLocalMax (fun w => ψ w + ε * G w) z := by
  intro w266182
  obtain ⟨r, hr, 𝓕, -, hbound, w424192⟩ := hloc z hz
  obtain ⟨f, hf, hfz⟩ := w424192 z (mem_ball_self hr)
  obtain ⟨w628694, w227800, -⟩ := hbound f hf z (mem_ball_self hr)
  have w842277 : IsLocalMax (fun w => f w + ε * G w) z := by
    filter_upwards [w266182, ball_mem_nhds z hr] with w hw hwb
    have hfw := (hbound f hf w hwb).2.2
    have hw' : ψ w + ε * G w ≤ ψ z + ε * G z := hw
    show f w + ε * G w ≤ f z + ε * G z
    rw [hfz]
    linarith
  have hsum : AnalyticAt ℝ (fun w => f w + ε * G w) z := w628694.add (analyticAt_const.mul hG)
  have hneg := w186895.1 (fun w => f w + ε * G w) z hsum w842277
  rw [w186895.2.1 f G ε z w628694 hG] at hneg
  nlinarith [mul_pos hε w915532]

private lemma w755425 (w186895 : w849272) {S : Finset ℂ} {c z : ℂ} (w055033 : z ∉ S)
    (w100591 : z ≠ c) : AnalyticAt ℝ (w112940 S c) z ∧ 0 < w183201 (w112940 S c) z := by
  obtain ⟨-, w745081, w463900⟩ := w186895
  have hsum : ∀ T : Finset ℂ, z ∉ T →
      AnalyticAt ℝ (fun w => ∑ a ∈ T, Real.log ‖w - a‖) z ∧
        w183201 (fun w => ∑ a ∈ T, Real.log ‖w - a‖) z = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty]
      exact ⟨analyticAt_const, by simp [w183201]⟩
    | insert a T ha ih =>
      intro hz
      have hza : z ≠ a := fun h => hz (h ▸ Finset.mem_insert_self _ _)
      have w650175 : z ∉ T := fun h => hz (Finset.mem_insert_of_mem h)
      obtain ⟨hT, w464745⟩ := ih w650175
      obtain ⟨w350689, w158765, -, -⟩ := w463900 a z hza
      have w990265 : (fun w => ∑ b ∈ insert a T, Real.log ‖w - b‖) =
          fun w => Real.log ‖w - a‖ + 1 * ∑ b ∈ T, Real.log ‖w - b‖ := by
        funext w
        rw [Finset.sum_insert ha, one_mul]
      rw [w990265]
      refine ⟨w350689.add (analyticAt_const.mul hT), ?_⟩
      rw [w745081 _ _ _ _ w350689 hT, w158765, w464745]
      ring
  obtain ⟨hS1, hS2⟩ := hsum S w055033
  obtain ⟨hc1, w009678, hi1, w264240⟩ := w463900 c z w100591
  have hmid : AnalyticAt ℝ (fun w => ∑ a ∈ S, Real.log ‖w - a‖ +
      (-((S.card : ℝ) + 1)) * Real.log ‖w - c‖) z := hS1.add (analyticAt_const.mul hc1)
  have w990265 : w112940 S c = fun w => (∑ a ∈ S, Real.log ‖w - a‖ +
      (-((S.card : ℝ) + 1)) * Real.log ‖w - c‖) + 1 * (‖w - c‖ ^ 2)⁻¹ := by
    funext w
    simp only [w112940]
    ring
  rw [w990265]
  refine ⟨hmid.add (analyticAt_const.mul hi1), ?_⟩
  rw [w745081 _ _ _ _ hmid hi1, w745081 _ _ _ _ hS1 hc1, hS2, w009678]
  linarith

private lemma w293636 {S : Finset ℂ} {ψ : ℂ → ℝ} {c : ℂ} (hc : c ∉ S)
    (w937357 : ∀ a ∈ S, ∀ ε > 0, ∀ᶠ t in 𝓝[≠] a, ψ t ≤ ε * -Real.log ‖t - a‖) {ε : ℝ} (hε : 0 < ε)
    (M : ℝ) {a : ℂ} (ha : a ∈ S) : ∀ᶠ z in 𝓝[≠] a, ψ z + ε * w112940 S c z < M := by
  classical
  set H : ℂ → ℝ := fun z => ∑ b ∈ S.erase a, Real.log ‖z - b‖ -
    ((S.card : ℝ) + 1) * Real.log ‖z - c‖ + (‖z - c‖ ^ 2)⁻¹ with hH
  have hsplit : ∀ z, w112940 S c z = Real.log ‖z - a‖ + H z := by
    intro z
    simp only [w112940, hH, ← Finset.add_sum_erase S (fun b => Real.log ‖z - b‖) ha]
    ring
  have hac : a ≠ c := fun h => hc (h ▸ ha)
  have hnorm : ∀ b : ℂ, ContinuousAt (fun z : ℂ => ‖z - b‖) a := fun b =>
    (continuous_id.sub continuous_const).norm.continuousAt
  have hsum : ContinuousAt (fun z => ∑ b ∈ S.erase a, Real.log ‖z - b‖) a := by
    refine tendsto_finsetSum _ fun b hb => ?_
    exact (hnorm b).log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm))
  have hnc : ‖a - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hac)
  have w809319 : ContinuousAt H a :=
    (hsum.sub (continuousAt_const.mul ((hnorm c).log hnc))).add
      (((hnorm c).pow 2).inv₀ (pow_ne_zero 2 hnc))
  have hB : ∀ᶠ z in 𝓝[≠] a, H z < H a + 1 :=
    nhdsWithin_le_nhds (w809319.eventually (Iio_mem_nhds (lt_add_one (H a))))
  have hψ := w937357 a ha (ε / 2) (half_pos hε)
  have w463900 : ∀ᶠ z in 𝓝[≠] a, Real.log ‖z - a‖ < 2 * (M - ε * (H a + 1)) / ε :=
    (Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_sub_self_nhdsNE a)).eventually_lt_atBot _
  filter_upwards [hB, hψ, w463900] with z w922698 hz2 hz3
  rw [hsplit]
  have h1 : ε * H z < ε * (H a + 1) := mul_lt_mul_of_pos_left w922698 hε
  have h2 : Real.log ‖z - a‖ * ε < 2 * (M - ε * (H a + 1)) := (lt_div_iff₀ hε).mp hz3
  nlinarith

private lemma w387236 {S : Finset ℂ} {ψ : ℂ → ℝ} (c : ℂ)
    (w738607 : ∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ψ t ≤ ε * Real.log ‖t‖) {ε : ℝ} (hε : 0 < ε)
    (M : ℝ) : ∀ᶠ z in Bornology.cobounded ℂ, ψ z + ε * w112940 S c z < M := by
  have hnorm := tendsto_norm_cobounded_atTop (E := ℂ)
  have w463900 : Tendsto (fun z : ℂ => Real.log ‖z‖) (Bornology.cobounded ℂ) atTop :=
    Real.tendsto_log_atTop.comp hnorm
  set C : ℝ := (2 * (S.card : ℝ) + 1) * Real.log 2 + 1 with hC
  filter_upwards [w738607 (ε / 2) (half_pos hε),
    hnorm.eventually_ge_atTop (∑ a ∈ S, ‖a‖ + 2 * ‖c‖ + 2),
    w463900.eventually_gt_atTop (2 * (ε * C - M) / ε)] with z hψ hR hL
  have w022392 : 0 ≤ ∑ a ∈ S, ‖a‖ := Finset.sum_nonneg fun a _ => norm_nonneg a
  have hz : 0 < ‖z‖ := by linarith [norm_nonneg c]
  have w440317 : Real.log (2 * ‖z‖) = Real.log 2 + Real.log ‖z‖ :=
    Real.log_mul two_ne_zero hz.ne'
  have hsum : ∑ a ∈ S, Real.log ‖z - a‖ ≤ (S.card : ℝ) * (Real.log 2 + Real.log ‖z‖) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun a ha => ?_
    have ha' : ‖a‖ ≤ ∑ b ∈ S, ‖b‖ :=
      Finset.single_le_sum (f := fun b => ‖b‖) (fun b _ => norm_nonneg b) ha
    have w800715 : ‖z‖ - ‖a‖ ≤ ‖z - a‖ := norm_sub_norm_le z a
    have w974735 : ‖z - a‖ ≤ ‖z‖ + ‖a‖ := norm_sub_le z a
    rw [← w440317]
    exact Real.log_le_log (by linarith [norm_nonneg c]) (by linarith [norm_nonneg c])
  have w100591 : ‖z‖ - ‖c‖ ≤ ‖z - c‖ := norm_sub_norm_le z c
  have w013583 : Real.log ‖z‖ - Real.log 2 ≤ Real.log ‖z - c‖ := by
    rw [← Real.log_div hz.ne' two_ne_zero]
    exact Real.log_le_log (by positivity) (by linarith)
  have hinv : (‖z - c‖ ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hcard : (0 : ℝ) ≤ (S.card : ℝ) + 1 := by positivity
  have w735892 := mul_le_mul_of_nonneg_left w013583 hcard
  have w696798 : w112940 S c z ≤ -Real.log ‖z‖ + C := by
    unfold w112940
    rw [hC]
    nlinarith
  have hL' : 2 * (ε * C - M) < Real.log ‖z‖ * ε := (div_lt_iff₀ hε).1 hL
  nlinarith [mul_le_mul_of_nonneg_left w696798 hε.le]

private lemma w963792 (w186895 : w849272) {S : Finset ℂ} {ψ : ℂ → ℝ}
    (hloc : w232576 S ψ)
    (w937357 : ∀ a ∈ S, ∀ ε > 0, ∀ᶠ t in 𝓝[≠] a, ψ t ≤ ε * -Real.log ‖t - a‖)
    (w738607 : ∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ψ t ≤ ε * Real.log ‖t‖)
    {c : ℂ} (hc : c ∉ S) {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) {t : ℂ} (ht : t ∉ S)
    (htc : r ≤ ‖t - c‖) :
    ∃ z, ‖z - c‖ = r ∧ ψ t + ε * w112940 S c t ≤ ψ z + ε * w112940 S c z := by
  classical
  set Φ : ℂ → ℝ := fun w => ψ w + ε * w112940 S c w
  set M := Φ t
  have hδ : ∀ a, ∃ δ > 0, a ∈ S → ∀ z, z ≠ a → ‖z - a‖ < δ → Φ z < M := by
    intro a
    by_cases ha : a ∈ S
    · have h := w293636 hc w937357 hε M ha
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
      obtain ⟨δ, hδ, h⟩ := h
      refine ⟨δ, hδ, fun _ z hza hz => h ?_ hza⟩
      rwa [dist_eq_norm]
    · exact ⟨1, one_pos, fun h => absurd h ha⟩
  choose δ w082940 hδ using hδ
  obtain ⟨w669257, -, w221876⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1
    (w387236 c w738607 hε M)
  have w965006 : ∀ z, M ≤ Φ z → ‖z‖ ≤ w669257 := by
    intro z hz
    by_contra h
    refine (w221876 ?_).not_ge hz
    simpa [mem_closedBall, dist_zero_right] using h
  have w752278 : ∀ z, M ≤ Φ z → ∀ a ∈ S, z ≠ a → δ a ≤ ‖z - a‖ := by
    intro z hz a ha hza
    by_contra h
    exact (hδ a ha z hza (not_le.1 h)).not_ge hz
  set K : Set ℂ := closedBall (0 : ℂ) (w669257 + 1) ∩ {z | r ≤ ‖z - c‖} ∩
    ⋂ a ∈ S, {z | δ a / 2 ≤ ‖z - a‖} with hK
  have w511185 : ∀ z, z ∈ K ↔ ‖z‖ ≤ w669257 + 1 ∧ r ≤ ‖z - c‖ ∧ ∀ a ∈ S, δ a / 2 ≤ ‖z - a‖ := by
    intro z
    simp only [hK, Set.mem_inter_iff, Set.mem_iInter₂, mem_closedBall, dist_zero_right,
      Set.mem_ofPred_eq, and_assoc]
  have w825365 : ∀ z ∈ K, z ∉ S ∧ z ≠ c := by
    intro z hz
    obtain ⟨-, w100591, hza⟩ := (w511185 z).1 hz
    refine ⟨fun w055033 => ?_, fun w379563 => ?_⟩
    · have h := hza z w055033
      rw [sub_self, norm_zero] at h
      linarith [w082940 z]
    · rw [w379563, sub_self, norm_zero] at w100591
      linarith
  have w858620 : t ∈ K := by
    refine (w511185 t).2 ⟨by linarith [w965006 t le_rfl], htc, fun a ha => ?_⟩
    have h := w752278 t le_rfl a ha (fun h => ht (h ▸ ha))
    linarith [w082940 a]
  have w812816 : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) (w669257 + 1)).of_isClosed_subset ?_
      (fun z hz => hz.1.1)
    exact (isClosed_closedBall.inter (isClosed_le continuous_const (by fun_prop))).inter
      (isClosed_biInter fun a _ => isClosed_le continuous_const (by fun_prop))
  have hcont : ContinuousOn Φ K := by
    intro z hz
    obtain ⟨w055033, w100591⟩ := w825365 z hz
    exact ((w791573 hloc w055033).add (continuousAt_const.mul
      (w755425 w186895 w055033 w100591).1.continuousAt)).continuousWithinAt
  obtain ⟨z, w769612, w768744⟩ := w812816.exists_isMaxOn ⟨t, w858620⟩ hcont
  have w229801 : M ≤ Φ z := isMaxOn_iff.1 w768744 t w858620
  obtain ⟨w055033, w100591⟩ := w825365 z w769612
  obtain ⟨-, w505982, -⟩ := (w511185 z).1 w769612
  refine ⟨z, ?_, w229801⟩
  rcases w505982.eq_or_lt with h | h
  · exact h.symm
  exfalso
  set V : Set ℂ := ball (0 : ℂ) (w669257 + 1) ∩ {w | r < ‖w - c‖} ∩
    ⋂ a ∈ S, {w | δ a / 2 < ‖w - a‖} with hV
  have hVopen : IsOpen V :=
    (isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))).inter
      (isOpen_biInter_finset fun a _ => isOpen_lt continuous_const (by fun_prop))
  have hzV : z ∈ V := by
    simp only [hV, Set.mem_inter_iff, Set.mem_iInter₂, mem_ball, dist_zero_right, Set.mem_ofPred_eq]
    refine ⟨⟨by linarith [w965006 z w229801], h⟩, fun a ha => ?_⟩
    have h' := w752278 z w229801 a ha (fun hza => w055033 (hza ▸ ha))
    linarith [w082940 a]
  have hVK : V ⊆ K := by
    intro w hw
    simp only [hV, Set.mem_inter_iff, Set.mem_iInter₂, mem_ball, dist_zero_right,
      Set.mem_ofPred_eq] at hw
    exact (w511185 w).2 ⟨hw.1.1.le, hw.1.2.le, fun a ha => (hw.2 a ha).le⟩
  have w503237 : IsLocalMax Φ z :=
    w768744.isLocalMax (Filter.mem_of_superset (hVopen.mem_nhds hzV) hVK)
  have hG := w755425 w186895 w055033 w100591
  exact w658087 w186895 hloc w055033 hG.1 hG.2 hε w503237

private lemma w190355 {S : Finset ℂ} {c z : ℂ} {r : ℝ} (hz : ‖z - c‖ = r) :
    w112940 S c z ≤ ∑ a ∈ S, (r + ‖c - a‖) - ((S.card : ℝ) + 1) * Real.log r + (r ^ 2)⁻¹ := by
  unfold w112940
  rw [hz]
  have hsum : ∑ a ∈ S, Real.log ‖z - a‖ ≤ ∑ a ∈ S, (r + ‖c - a‖) := by
    refine Finset.sum_le_sum fun a _ => ?_
    calc Real.log ‖z - a‖ ≤ ‖z - a‖ := Real.log_le_self (norm_nonneg _)
      _ ≤ ‖z - c‖ + ‖c - a‖ := norm_sub_le_norm_sub_add_norm_sub z c a
      _ = r + ‖c - a‖ := by rw [hz]
  linarith

private lemma w805161 (w186895 : w849272) {S : Finset ℂ} {ψ : ℂ → ℝ}
    (hloc : w232576 S ψ)
    (w937357 : ∀ a ∈ S, ∀ ε > 0, ∀ᶠ t in 𝓝[≠] a, ψ t ≤ ε * -Real.log ‖t - a‖)
    (w738607 : ∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ψ t ≤ ε * Real.log ‖t‖)
    {t c : ℂ} (ht : t ∉ S) (hc : c ∉ S) : ψ t ≤ ψ c := by
  by_cases htc : t = c
  · rw [htc]
  have hdist : 0 < ‖t - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr htc)
  refine le_of_forall_pos_lt_add fun η hη => ?_
  obtain ⟨w575353, hr0, hball⟩ :=
    Metric.continuousAt_iff.mp (w791573 hloc hc) (η / 2) (by positivity)
  obtain ⟨r, w125413⟩ : ∃ r, r = min (w575353 / 2) (‖t - c‖ / 2) := ⟨_, rfl⟩
  have hr : 0 < r := w125413 ▸ lt_min (by positivity) (by positivity)
  have w098450 : r ≤ ‖t - c‖ := w125413 ▸ (min_le_right _ _).trans (by linarith)
  have w342705 : r < w575353 := w125413 ▸ (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ a ∈ S, (r + ‖c - a‖) - ((S.card : ℝ) + 1) * Real.log r + (r ^ 2)⁻¹ :=
    ⟨_, rfl⟩
  obtain ⟨D, w527052⟩ : ∃ D, D = |B - w112940 S c t| + 1 := ⟨_, rfl⟩
  have hD : 0 < D := w527052 ▸ by positivity
  have hε : 0 < η / (2 * D) := by positivity
  obtain ⟨z, hz, hle⟩ := w963792 w186895 hloc w937357 w738607 hc hr hε ht w098450
  have w095202 : ψ z < ψ c + η / 2 := by
    have h := hball (x := z) (by rw [dist_eq_norm, hz]; exact w342705)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).2]
  have hwz : η / (2 * D) * w112940 S c z ≤ η / (2 * D) * B :=
    mul_le_mul_of_nonneg_left (hB ▸ w190355 hz) hε.le
  have key : η / (2 * D) * (B - w112940 S c t) ≤ η / 2 := by
    calc η / (2 * D) * (B - w112940 S c t) ≤ η / (2 * D) * D := by
          gcongr
          linarith [le_abs_self (B - w112940 S c t)]
      _ = η / 2 := by field_simp
  nlinarith [hle, hwz, key, w095202]

theorem w908308 : w285108 := by
  intro w186895 S ψ hloc w937357 w738607 t ht t' ht'
  exact le_antisymm (w805161 w186895 hloc w937357 w738607 ht ht')
    (w805161 w186895 hloc w937357 w738607 ht' ht)

end w810138.w468798
