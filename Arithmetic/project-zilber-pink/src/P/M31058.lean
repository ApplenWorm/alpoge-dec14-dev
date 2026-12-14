module
public import P.M99931

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580

open w883580.v088177 MeasureTheory

private def w494342 (B : ℕ) (c : ℝ) (d : ℕ) (y : ℝ) : ℝ := if d < w990651 B c y then 1 else 0

private def w162201 (B A : ℕ) (j u w : ℝ) (a d : ℕ) : ℝ → ℝ :=
  (Set.Ioc j u).indicator fun μ =>
    (w494342 B (w070083 B A a) d (μ / w) - w494342 B (w070083 B A (a + 1)) d (μ / w)) / μ

private def w297451 (g : w566519) (B A : ℕ) (w : ℝ) (a d i : ℕ) : ℝ :=
  w494342 B (w070083 B A (a + 1)) d (g.β * Real.exp (i * g.η) / w) -
    w494342 B (w070083 B A (a + 1)) d (g.β * Real.exp ((i + 1) * g.η) / w)

private def w036968 (g : w566519) (B A : ℕ) (w : ℝ) (L I a d : ℕ) (μ : ℝ) : ℝ :=
  ∑ i ∈ Finset.Ico L I, (g.w158275 i).indicator (fun x => w297451 g B A w a d i / x) μ

private theorem w116029 (B : ℕ) (c : ℝ) : Antitone fun μ : ℝ => w990651 B c μ := by
  intro μ μ' h
  unfold w990651
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.trans_le (w430046 B i h)⟩

private theorem w055858 (B : ℕ) (c : ℝ) (d : ℕ) {w : ℝ} (hw : 0 < w) :
    Measurable fun μ : ℝ => w494342 B c d (μ / w) := by
  have hmono : Antitone fun μ : ℝ => w990651 B c (μ / w) :=
    fun x y hxy => w116029 B c (div_le_div_of_nonneg_right hxy hw.le)
  have hm := hmono.measurable
  unfold w494342
  exact Measurable.ite (hm (MeasurableSet.of_discrete (s := {n : ℕ | d < n}))) measurable_const
    measurable_const

private theorem w494313 (B : ℕ) (c : ℝ) (d : ℕ) (y : ℝ) : 0 ≤ w494342 B c d y ∧ w494342 B c d y ≤ 1 := by
  unfold w494342
  split_ifs <;> norm_num

private theorem w509384 (B : ℕ) (c : ℝ) (n : ℕ) (y : ℝ) :
    ∑ d ∈ Finset.Ico 1 n, w494342 B c d y ≤ w990651 B c y := by
  unfold w494342
  rw [Finset.sum_boole]
  have hsub : (Finset.Ico 1 n).filter (fun d => d < w990651 B c y) ⊆ Finset.range (w990651 B c y) := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢
    exact hd.2
  have h := Finset.card_le_card hsub
  rw [Finset.card_range] at h
  exact_mod_cast h

private theorem w108138 {B A : ℕ} {j u w : ℝ} (hj : 0 < j) (hw : 0 < w) (a d : ℕ) :
    Integrable (w162201 B A j u w a d) := by
  unfold w162201
  rw [integrable_indicator_iff measurableSet_Ioc]
  have hmeas : Measurable fun μ : ℝ =>
      (w494342 B (w070083 B A a) d (μ / w) - w494342 B (w070083 B A (a + 1)) d (μ / w)) / μ :=
    ((w055858 B _ d hw).sub (w055858 B _ d hw)).div measurable_id
  refine Measure.integrableOn_of_bounded (M := j⁻¹) ?_ hmeas.aestronglyMeasurable ?_
  · rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : 0 < μ := lt_trans hj hμ.1
    have h1 := w494313 B (w070083 B A a) d (μ / w)
    have h2 := w494313 B (w070083 B A (a + 1)) d (μ / w)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hμ0]
    have habs : |w494342 B (w070083 B A a) d (μ / w) - w494342 B (w070083 B A (a + 1)) d (μ / w)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    calc _ ≤ 1 / μ := div_le_div_of_nonneg_right habs hμ0.le
      _ ≤ j⁻¹ := by
        rw [one_div]
        exact inv_anti₀ hj hμ.1.le

private theorem w156393 (g : w566519) (i : ℕ) : 0 < g.β * Real.exp (i * g.η) :=
  mul_pos g.w751549 (Real.exp_pos _)

private theorem w569453 (g : w566519) (i : ℕ) (c : ℝ) :
    IntegrableOn (fun x : ℝ => c / x) (g.w158275 i) := by
  have hp := w156393 g i
  have hc : ContinuousOn (fun x : ℝ => c / x)
      (Set.Icc (g.β * Real.exp (i * g.η)) (g.β * Real.exp ((i + 1) * g.η))) :=
    continuousOn_const.div continuousOn_id fun x hx => (lt_of_lt_of_le hp hx.1).ne'
  exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

private theorem w618800 (g : w566519) (i : ℕ) : MeasurableSet (g.w158275 i) := measurableSet_Ioc

private theorem w900272 (g : w566519) (i : ℕ) (c : ℝ) :
    Integrable fun μ => (g.w158275 i).indicator (fun x : ℝ => c / x) μ :=
  (integrable_indicator_iff (w618800 g i)).2 (w569453 g i c)

private theorem w165675 (g : w566519) (B A : ℕ) (w : ℝ) (L I a d : ℕ) :
    Integrable (w036968 g B A w L I a d) := by
  unfold w036968
  exact integrable_finsetSum _ fun i _ => w900272 g i _

private theorem w803512 (g : w566519) (i : ℕ) (c : ℝ) :
    ∫ x in g.w158275 i, c / x = c * g.η := by
  have hp := w156393 g i
  have hq : 0 < g.β * Real.exp ((i + 1) * g.η) := mul_pos g.w751549 (Real.exp_pos _)
  have hpq : g.β * Real.exp (i * g.η) ≤ g.β * Real.exp ((i + 1) * g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [g.w890138])) g.w751549.le
  unfold w566519.w158275
  rw [← intervalIntegral.integral_of_le hpq]
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hp hq, mul_div_mul_left _ _ g.w751549.ne',
    ← Real.exp_sub, Real.log_exp]
  ring

private theorem w929035 (g : w566519) (B A : ℕ) (w : ℝ) (L I a d : ℕ) :
    ∫ μ in Set.Ioi (0 : ℝ), w036968 g B A w L I a d μ = ∑ i ∈ Finset.Ico L I, w297451 g B A w a d i * g.η := by
  unfold w036968
  rw [integral_finsetSum _ fun i _ => (w900272 g i _).integrableOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsub : g.w158275 i ⊆ Set.Ioi 0 := fun x hx => lt_trans (w156393 g i) hx.1
  rw [setIntegral_indicator (w618800 g i), Set.inter_eq_right.2 hsub, w803512]

private theorem w002654 (g : w566519) (B A : ℕ) (w : ℝ) (a d : ℕ) {L I : ℕ} (w251804 : L ≤ I) :
    ∑ i ∈ Finset.Ico L I, w297451 g B A w a d i =
      w494342 B (w070083 B A (a + 1)) d (g.β * Real.exp (L * g.η) / w) -
        w494342 B (w070083 B A (a + 1)) d (g.β * Real.exp (I * g.η) / w) := by
  induction I, w251804 using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ih]
    unfold w297451
    push_cast
    ring

private theorem w697908 (g : w566519) (B A : ℕ) {w : ℝ} (hw : 0 < w) (a n : ℕ) {L I : ℕ}
    (w251804 : L ≤ I) :
    ∑ d ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Ico L I, w297451 g B A w a d i ≤ (w985889 B : ℝ) / 8 + 3 := by
  simp_rw [w002654 g B A w a _ w251804]
  set y := g.β * Real.exp (L * g.η) / w
  have hy : 0 < y := div_pos (w156393 g L) hw
  have hc : 0 ≤ w070083 B A (a + 1) := by
    unfold w070083 w039292
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num)
      (Real.log_nonneg (by unfold w985889; norm_cast; omega)))) (Nat.cast_nonneg _)
  calc _ ≤ ∑ d ∈ Finset.Ico 1 n, w494342 B (w070083 B A (a + 1)) d y :=
        Finset.sum_le_sum fun d _ => by linarith [(w494313 B (w070083 B A (a + 1)) d
          (g.β * Real.exp (I * g.η) / w)).1]
    _ ≤ w990651 B (w070083 B A (a + 1)) y := w509384 _ _ _ _
    _ ≤ v538031 B (w070083 B A (a + 1)) y := by
        unfold v538031
        exact_mod_cast le_max_right _ _
    _ ≤ _ := w991492 hc hy

private theorem w827241 {B A m' : ℕ} {j u w : ℝ} (hj : 0 < j) (w844594 : j ≤ u) (hw : 0 < w)
    (w236632 : w985889 B ≤ m') (n : ℕ) :
    ∑ a ∈ Finset.range A, ∑ d ∈ Finset.Ico 1 n, ∫ μ in Set.Ioi (0 : ℝ), w162201 B A j u w a d μ ≤
      m' * Real.log (u / j) := by
  have hint := fun a d => w108138 (B := B) (A := A) (u := u) hj hw a d
  have hswap : ∑ a ∈ Finset.range A, ∑ d ∈ Finset.Ico 1 n, ∫ μ in Set.Ioi (0 : ℝ), w162201 B A j u w a d μ =
      ∫ μ in Set.Ioi (0 : ℝ), ∑ a ∈ Finset.range A, ∑ d ∈ Finset.Ico 1 n, w162201 B A j u w a d μ := by
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun d _ => (hint a d).integrableOn]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun d _ => (hint a d).integrableOn]
  have hu : 0 < u := lt_of_lt_of_le hj w844594
  have w700477 : IntegrableOn (fun x : ℝ => (m' : ℝ) / x) (Set.Ioc j u) := by
    have hc : ContinuousOn (fun x : ℝ => (m' : ℝ) / x) (Set.Icc j u) :=
      continuousOn_const.div continuousOn_id fun x hx => (lt_of_lt_of_le hj hx.1).ne'
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [hswap]
  calc _ ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc j u).indicator (fun x : ℝ => (m' : ℝ) / x) μ := by
        refine setIntegral_mono
          (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun d _ => hint a d).integrableOn
          ((integrable_indicator_iff measurableSet_Ioc).2 w700477).integrableOn fun μ => ?_
        by_cases hμ : μ ∈ Set.Ioc j u
        · have hμ0 : 0 < μ := lt_trans hj hμ.1
          simp only [w162201, Set.indicator_of_mem hμ]
          rw [Finset.sum_comm]
          simp_rw [← Finset.sum_div]
          apply div_le_div_of_nonneg_right _ hμ0.le
          have w427663 : ∀ d, ∑ a ∈ Finset.range A, (w494342 B (w070083 B A a) d (μ / w) -
              w494342 B (w070083 B A (a + 1)) d (μ / w)) =
              w494342 B (w070083 B A 0) d (μ / w) - w494342 B (w070083 B A A) d (μ / w) :=
            fun d => Finset.sum_range_sub' (fun a => w494342 B (w070083 B A a) d (μ / w)) A
          simp_rw [w427663]
          calc _ ≤ ∑ d ∈ Finset.Ico 1 n, w494342 B (w070083 B A 0) d (μ / w) :=
                Finset.sum_le_sum fun d _ => by
                  linarith [(w494313 B (w070083 B A A) d (μ / w)).1]
            _ ≤ w990651 B (w070083 B A 0) (μ / w) := w509384 _ _ _ _
            _ ≤ (w985889 B : ℝ) := by
                exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range _).le
            _ ≤ m' := by exact_mod_cast w236632
        · simp [w162201, Set.indicator_of_notMem hμ]
    _ = m' * Real.log (u / j) := by
        have hsub : Set.Ioc j u ⊆ Set.Ioi 0 := fun x hx => lt_trans hj hx.1
        rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 hsub,
          ← intervalIntegral.integral_of_le w844594]
        simp_rw [div_eq_mul_inv]
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hj hu, div_eq_mul_inv]

section
variable {κ : ℕ} {ω : v052466} {g : w566519} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA w563421 : ℕ → ℕ}

def w649739 (hT : w760944 g L m (2 ^ h) k wd r iA w563421) (ℓ : ℝ) (α a : Fin (2 ^ h)) (d : ℕ) : ℝ :=
  ∫ μ in Set.Ioi (0 : ℝ),
    ((w085832 m (2 ^ h) k wd (r α) (w794037 g L m ℓ wd) (w347701 hT α a α.isLt) α a d μ : ℝ) -
      ((w347701 hT α a α.isLt).w114037 (iA α) d μ : ℝ)) ^ 2 / μ

private theorem w608193 (hR : w264242 κ ω g L m h k Y ℓ S G wd)
    (hT : w760944 g L m (2 ^ h) k wd r iA w563421) (hE : w878463 g L m h ℓ wd iA w563421)
    (α a : Fin (2 ^ h)) {d : ℕ} (hd : 1 ≤ d) :
    w649739 hT ℓ α a d ≤
      (∫ μ in Set.Ioi (0 : ℝ), w162201 (w592532 m) (2 ^ h) (g.w274817 L)
          (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ) +
        ∫ μ in Set.Ioi (0 : ℝ), w036968 g (w592532 m) (2 ^ h) (r α * wd) L (iA α) a d μ := by
  have hj : 0 < g.w274817 L := mul_pos g.w751549 (Real.exp_pos _)
  have w468997 := hT.w058798 α α.isLt
  have hw : 0 < r α * wd := mul_pos (by linarith [w468997.1]) hT.w529570
  have h1 := w108138 (B := w592532 m) (A := 2 ^ h) (u := g.β * Real.exp (iA α * g.η)) hj hw a d
  have h2 := w165675 g (w592532 m) (2 ^ h) (r α * wd) L (iA α) a d
  rw [← integral_add h1.integrableOn h2.integrableOn]
  refine integral_mono_of_nonneg ?_ (h1.add h2).integrableOn ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    exact div_nonneg (sq_nonneg _) (le_of_lt hμ)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : 0 < μ := hμ
    beta_reduce
    by_cases w257032 : μ ≤ g.w274817 L
    · rw [w417525 hR hT hE α a d hμ0 w257032]
      have hf : w162201 (w592532 m) (2 ^ h) (g.w274817 L) (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ
          = 0 := Set.indicator_of_notMem (fun h' => not_lt.2 w257032 h'.1) _
      have ht : w036968 g (w592532 m) (2 ^ h) (r α * wd) L (iA α) a d μ = 0 := by
        unfold w036968
        refine Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (fun h' => ?_) _
        have w467514 : L ≤ i := (Finset.mem_Ico.1 hi).1
        have hle : g.w274817 L ≤ g.β * Real.exp (i * g.η) := by
          unfold w566519.w274817 w566519.w400052
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
            (by exact_mod_cast w467514) g.w890138.le)) g.w751549.le
        exact absurd (lt_of_le_of_lt hle h'.1) (not_lt.2 w257032)
      simp [hf, ht]
    · have w392645 : g.w274817 L < μ := lt_of_not_ge w257032
      refine (div_le_div_of_nonneg_right (w621031 hR hT hE α a hd w392645) hμ0.le).trans
        (le_of_eq ?_)
      rw [add_div, Finset.sum_div]
      congr 1
      · unfold w162201 w494342
        by_cases w069185 : μ ≤ g.β * Real.exp (iA α * g.η)
        · rw [Set.indicator_of_mem (show μ ∈ Set.Ioc (g.w274817 L) _ from ⟨w392645, w069185⟩)]
          simp [w069185]
        · rw [Set.indicator_of_notMem (fun h' => w069185 h'.2)]
          simp [w069185]
      · unfold w036968
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases w494011 : μ ∈ g.w158275 i
        · rw [Set.indicator_of_mem w494011, Set.indicator_of_mem w494011, Pi.one_apply, one_mul]
          rfl
        · rw [Set.indicator_of_notMem w494011, Set.indicator_of_notMem w494011, zero_mul, zero_div]

theorem w121339 (hR : w264242 κ ω g L m h k Y ℓ S G wd)
    (hT : w760944 g L m (2 ^ h) k wd r iA w563421) (hE : w878463 g L m h ℓ wd iA w563421)
    (α : Fin (2 ^ h)) :
    ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), w649739 hT ℓ α a d ≤
      m * (Real.log ((m : ℝ) * wd / g.w274817 L) + 1) + (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3) := by
  have hα := α.isLt
  have hj : 0 < g.w274817 L := mul_pos g.w751549 (Real.exp_pos _)
  have w468997 := hT.w058798 α hα
  have hw : 0 < r α * wd := mul_pos (by linarith [w468997.1]) hT.w529570
  have w721472 := hT.w529570
  have w413653 := hE.1 α hα
  have w462342 : 12 ≤ m := hT.m_ge
  have hm : (12 : ℝ) ≤ m := by exact_mod_cast w462342
  have w236632 : w985889 (w592532 m) ≤ m := by
    unfold w985889 w592532
    omega
  have w251804 : L ≤ iA α := (hT.tiles α hα).1
  have w061372 : g.w274817 L ≤ wd := by
    have hp : (1 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) := one_le_pow₀ (by linarith)
    exact le_trans (le_mul_of_one_le_right hj.le hp) hR.w622578
  have w844594 : g.w274817 L ≤ g.β * Real.exp (iA α * g.η) := by
    have w830387 := w413653.2.2.1
    nlinarith
  have w691808 : 0 < (m : ℝ) * wd / g.w274817 L := div_pos (by positivity) hj
  have w463900 : Real.log (g.β * Real.exp (iA α * g.η) / g.w274817 L) ≤
      Real.log ((m : ℝ) * wd / g.w274817 L) + 1 := by
    have he : 1.3 * Real.exp g.η ≤ Real.exp 1 := by
      have h1 : Real.exp 1 = Real.exp (1 - g.η) * Real.exp g.η := by
        rw [← Real.exp_add]
        ring_nf
      have h2 : (1 - g.η) + 1 ≤ Real.exp (1 - g.η) := Real.add_one_le_exp _
      have h3 := g.w551512
      rw [h1]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have hu := w413653.2.2.2.1
    have hle : g.β * Real.exp (iA α * g.η) / g.w274817 L ≤ (m : ℝ) * wd / g.w274817 L * Real.exp 1 := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hj.le
      calc _ ≤ 1.3 * ((m : ℝ) * wd) * Real.exp g.η := hu
        _ = ((m : ℝ) * wd) * (1.3 * Real.exp g.η) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
    calc _ ≤ Real.log ((m : ℝ) * wd / g.w274817 L * Real.exp 1) :=
          Real.log_le_log (div_pos (lt_of_lt_of_le hj w844594) hj) hle
      _ = _ := by rw [Real.log_mul w691808.ne' (Real.exp_pos _).ne', Real.log_exp]
  have w623877 : ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
      w162201 (w592532 m) (2 ^ h) (g.w274817 L) (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ ≤
      m * (Real.log ((m : ℝ) * wd / g.w274817 L) + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun a => ∑ d ∈ Finset.Ico 1 (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
      w162201 (w592532 m) (2 ^ h) (g.w274817 L) (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ)]
    exact (w827241 hj w844594 hw w236632 _).trans
      (mul_le_mul_of_nonneg_left w463900 (Nat.cast_nonneg _))
  have w522194 : ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
      w036968 g (w592532 m) (2 ^ h) (r α * wd) L (iA α) a d μ ≤
      (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3) := by
    have w313712 : ∀ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
        w036968 g (w592532 m) (2 ^ h) (r α * wd) L (iA α) a d μ ≤ g.η * ((m : ℝ) / 8 + 3) := by
      intro a
      simp_rw [w929035, ← Finset.sum_mul]
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ g.w890138.le
      refine (w697908 g _ _ hw _ _ w251804).trans ?_
      have : (w985889 (w592532 m) : ℝ) ≤ m := by exact_mod_cast w236632
      linarith
    calc _ ≤ ∑ _a : Fin (2 ^ h), g.η * ((m : ℝ) / 8 + 3) := Finset.sum_le_sum fun a _ => w313712 a
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  calc _ ≤ ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m),
        ((∫ μ in Set.Ioi (0 : ℝ), w162201 (w592532 m) (2 ^ h) (g.w274817 L)
            (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ) +
          ∫ μ in Set.Ioi (0 : ℝ), w036968 g (w592532 m) (2 ^ h) (r α * wd) L (iA α) a d μ) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun d hd =>
          w608193 hR hT hE α a (Finset.mem_Ico.1 hd).1
    _ = _ := by simp only [Finset.sum_add_distrib]
    _ ≤ _ := add_le_add w623877 w522194

end

end w883580
