module

public import P.M11484
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace w920300.Filter.w052702

def w173384 (ε w499190 : ℝ) (e : Fin 3 → ℤ) : Set ℝ :=
  {μ | μ ∈ Set.Ioc (ε * w499190) w499190 ∧ ev (μ / w499190) = e ∧ 0 < v593690 (μ / w499190)}

private theorem w953180 (v : Fin 3) : Measurable (fun x : ℝ => ((ev x v : ℤ) : ℝ)) := by
  have h : (fun x : ℝ => ((ev x v : ℤ) : ℝ)) =
      fun x => 1 + ∑ v' ∈ Finset.univ.erase v, ((⌊A v' / x⌋ : ℤ) : ℝ) := by
    funext x
    simp [ev]
  rw [h]
  exact measurable_const.add (Finset.measurable_sum _ fun v' _ =>
    measurable_from_top.comp ((measurable_const.div measurable_id).floor))

private theorem w624353 : Measurable v593690 := by
  have h : v593690 = fun x => max 0 (x - ∑ v, |v599770 v - ((ev x v : ℤ) : ℝ) * x|) / 2 := by
    funext x
    rfl
  rw [h]
  exact (measurable_const.max (measurable_id.sub (Finset.measurable_sum _ fun v _ =>
    continuous_abs.measurable.comp
      (measurable_const.sub ((w953180 v).mul measurable_id))))).div_const 2

private theorem w005857 {x : ℝ} (h : 0 < v593690 x) : 0 < x := by
  by_contra hx
  rw [not_lt] at hx
  have hs : 0 ≤ ∑ v, |v599770 v - ((ev x v : ℤ) : ℝ) * x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h0 : v593690 x = 0 := by
    unfold v593690
    rw [max_eq_left (by linarith)]
    simp
  linarith

private theorem w839109 (ε w499190 : ℝ) (e : Fin 3 → ℤ) : MeasurableSet (w173384 ε w499190 e) := by
  have w000881 : {μ : ℝ | ev (μ / w499190) = e} =
      ⋂ v, (fun μ : ℝ => ((ev (μ / w499190) v : ℤ) : ℝ)) ⁻¹' {((e v : ℤ) : ℝ)} := by
    ext μ
    simp [funext_iff]
  have hB : MeasurableSet {μ : ℝ | ev (μ / w499190) = e} := by
    rw [w000881]
    exact MeasurableSet.iInter fun v =>
      ((w953180 v).comp (measurable_id.div_const w499190)) (measurableSet_singleton _)
  have hC : MeasurableSet {μ : ℝ | 0 < v593690 (μ / w499190)} :=
    measurableSet_lt measurable_const (w624353.comp (measurable_id.div_const w499190))
  exact measurableSet_Ioc.inter (hB.inter hC)

theorem w875087 {ε w499190 : ℝ} (hε : 0 < ε) (w378092 : 0 < w499190) :
    ∃ E : Finset (Fin 3 → ℤ), (∀ e, MeasurableSet (w173384 ε w499190 e)) ∧
      ∑ e ∈ E, ∫ μ in w173384 ε w499190 e, v593690 (μ / w499190) / μ = ∫ x in Set.Ioc ε 1, v593690 x / x := by
  classical
  set g : ℝ → ℝ := fun μ => v593690 (μ / w499190) / μ with hg
  have hgm : Measurable g := (w624353.comp (measurable_id.div_const w499190)).div measurable_id
  have hint : IntegrableOn g (Set.Ioc (ε * w499190) w499190) := by
    refine Measure.integrableOn_of_bounded (M := 1 / (2 * w499190)) measure_Ioc_lt_top.ne
      hgm.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun μ hμ => ?_
    have hμ0 : 0 < μ := lt_trans (mul_pos hε w378092) hμ.1
    have hD0 : 0 ≤ v593690 (μ / w499190) := w544397 _
    have hD1 : v593690 (μ / w499190) ≤ μ / w499190 / 2 := w022027 (div_pos hμ0 w378092).le
    simp only [hg]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hD0 hμ0.le), div_le_iff₀ hμ0]
    calc v593690 (μ / w499190) ≤ μ / w499190 / 2 := hD1
      _ = 1 / (2 * w499190) * μ := by field_simp
  let E : Finset (Fin 3 → ℤ) := (w220289 hε).1.toFinset
  refine ⟨E, w839109 ε w499190, ?_⟩
  have hdisj : Set.Pairwise (E : Set (Fin 3 → ℤ)) (Function.onFun Disjoint (w173384 ε w499190)) := by
    intro e _ e' _ w713276
    refine Set.disjoint_left.2 fun μ h h' => w713276 ?_
    exact h.2.1.symm.trans h'.2.1
  have hsub : (⋃ e ∈ E, w173384 ε w499190 e) ⊆ Set.Ioc (ε * w499190) w499190 := by
    intro μ hμ
    simp only [Set.mem_iUnion] at hμ
    obtain ⟨e, _, h⟩ := hμ
    exact h.1
  have w579418 : ∀ μ ∈ Set.Ioc (ε * w499190) w499190 \ ⋃ e ∈ E, w173384 ε w499190 e, g μ = 0 := by
    intro μ hμ
    have hμ0 : 0 < μ := lt_trans (mul_pos hε w378092) hμ.1.1
    have hx : μ / w499190 ∈ Set.Ioc ε 1 :=
      ⟨(lt_div_iff₀ w378092).2 hμ.1.1, (div_le_one w378092).2 hμ.1.2⟩
    have hD : v593690 (μ / w499190) = 0 := by
      by_contra w713276
      have hpos : 0 < v593690 (μ / w499190) := lt_of_le_of_ne (w544397 _) (Ne.symm w713276)
      apply hμ.2
      simp only [Set.mem_iUnion]
      refine ⟨ev (μ / w499190), ?_, hμ.1, rfl, hpos⟩
      simp only [E, Set.Finite.mem_toFinset]
      exact ⟨μ / w499190, hx, rfl⟩
    simp [hg, hD]
  have hsum : ∑ e ∈ E, ∫ μ in w173384 ε w499190 e, g μ = ∫ μ in Set.Ioc (ε * w499190) w499190, g μ := by
    rw [← integral_biUnion_finset E (fun e _ => w839109 ε w499190 e) hdisj
      (fun e _ => hint.mono_set fun μ h => h.1),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hsub w579418]
  rw [hsum]
  rcases le_or_gt ε 1 with h1 | h1
  · rw [← intervalIntegral.integral_of_le h1,
      ← intervalIntegral.integral_of_le (by nlinarith : ε * w499190 ≤ w499190)]
    have w990265 : (fun x => v593690 x / x) = fun x => w499190 * g (w499190 * x) := by
      funext x
      simp only [hg]
      rw [mul_div_cancel_left₀ _ w378092.ne', ← mul_div_assoc, mul_div_mul_left _ _ w378092.ne']
    have hc := intervalIntegral.integral_comp_mul_left (a := ε) (b := 1) g w378092.ne'
    rw [w990265, intervalIntegral.integral_const_mul, hc, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ w378092.ne', one_mul, mul_one, mul_comm w499190 ε]
  · have hA : Set.Ioc ε 1 = ∅ := Set.Ioc_eq_empty (not_lt.2 h1.le)
    have hB : Set.Ioc (ε * w499190) w499190 = ∅ := Set.Ioc_eq_empty (not_lt.2 (by nlinarith))
    rw [hA, hB]
    simp

theorem w221184 {ε w499190 : ℝ} (w378092 : 0 < w499190) : w173384 ε w499190 (fun _ => 1) ⊆ Set.Ioc (w499190 / 2) w499190 := by
  intro μ hμ
  obtain ⟨hI, he, hD⟩ := hμ
  have hx : 0 < μ / w499190 := w005857 hD
  have h2 : ev (μ / w499190) 2 = 1 := by rw [he]
  have hs : ∑ v' ∈ Finset.univ.erase (2 : Fin 3), ⌊A v' / (μ / w499190)⌋ = 0 := by
    unfold ev at h2
    linarith
  have hnn : ∀ v' ∈ Finset.univ.erase (2 : Fin 3), 0 ≤ ⌊A v' / (μ / w499190)⌋ := by
    intro v' _
    refine Int.floor_nonneg.2 (div_nonneg ?_ hx.le)
    fin_cases v' <;> simp [A] <;> norm_num
  have h0 : ⌊A 0 / (μ / w499190)⌋ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hs 0 (by decide)
  have hlt : A 0 / (μ / w499190) < 1 := by
    have := Int.floor_eq_zero_iff.1 h0
    exact this.2
  have w671926 : A 0 = 2 / 5 := by simp [A]
  rw [w671926, div_lt_one hx] at hlt
  have w117673 := (w176579 hlt hD).1
  refine ⟨?_, hI.2⟩
  rw [lt_div_iff₀ w378092] at w117673
  linarith

theorem w036982 {ε w499190 : ℝ} (w378092 : 0 < w499190) {e : Fin 3 → ℤ} (he : e ≠ fun _ => 1) :
    w173384 ε w499190 e ⊆ Set.Ioc (ε * w499190) (2 / 5 * w499190) := by
  intro μ hμ
  obtain ⟨hI, w000881, _⟩ := hμ
  refine ⟨hI.1, ?_⟩
  by_contra hgt
  rw [not_le] at hgt
  have hx : 2 / 5 < μ / w499190 := by rw [lt_div_iff₀ w378092]; linarith
  apply he
  rw [← w000881]
  funext v
  exact w954274 hx v

end w920300.Filter.w052702
