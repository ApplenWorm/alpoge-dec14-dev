module
public import P.M40322
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import P.M65306

@[expose] public section

open MeasureTheory
noncomputable section
namespace w883580.w648824

def w464261 (t lam μ : ℝ) : ℝ := 2 * min 1 (μ / t) - 2 * μ / lam - 1

def w683382 (j : ℕ) (lo hi : ℝ) (i : ℕ) (μ : ℝ) : ℝ := if i < j ∧ μ ∈ Set.Ioo lo hi then 1 else 0

def w104644 (j : ℕ) (de e w040587 w844682 w410407 w013148 w951282 lL : ℝ) (i : ℕ) (μ : ℝ) : ℝ :=
  max (min (4 * (w825613.v872073 (w464261 w040587 w844682 μ) e ((4 * j + 2) ^ 3) i - w825613.v872073 1 0 ((4 * j + 2) ^ 3) j)) 1 +
      min (20 / de * w825613.v872073 (w464261 w410407 w013148 μ) e ((4 * j + 2) ^ 3) i) 1 +
      min (20 / de * w825613.v872073 (w464261 w951282 lL μ) e ((4 * j + 2) ^ 3) i) 1 - 2) 0

theorem w608862 {t lam μ : ℝ} (w605702 : 0 < lam) (hμ : 0 ≤ μ) : w464261 t lam μ ≤ 1 := by
  unfold w464261
  have h1 : min 1 (μ / t) ≤ 1 := min_le_left _ _
  have h2 : 0 ≤ 2 * μ / lam := div_nonneg (by linarith) w605702.le
  linarith

theorem w590280 (t lam : ℝ) : Measurable (w464261 t lam) := by
  unfold w464261
  exact (((measurable_const.min (measurable_id.div_const t)).const_mul 2).sub
    ((measurable_id.const_mul 2).div_const lam)).sub measurable_const

theorem w610216 {t lam μ : ℝ} (ht : 0 < t) (w326185 : t ≤ lam) (hμ : μ ≤ 0) : w464261 t lam μ ≤ -1 := by
  unfold w464261
  have w605702 : 0 < lam := ht.trans_le w326185
  have h1 : min 1 (μ / t) ≤ μ / t := min_le_right _ _
  have h2 : μ / t ≤ μ / lam := by
    rw [div_le_div_iff₀ ht w605702]
    nlinarith
  have h3 : 2 * μ / lam = 2 * (μ / lam) := by ring
  linarith

theorem w847090 {t lam : ℝ} (ht : 0 < t) (w326185 : t ≤ lam) (μ : ℝ) : w464261 t lam μ ≤ 1 := by
  rcases le_total 0 μ with hμ | hμ
  · exact w608862 (ht.trans_le w326185) hμ
  · linarith [w610216 ht w326185 hμ]

theorem w664453 {lo hi t lam : ℝ} {N : ℕ} (hN : 0 < N) (hlo : 0 < lo) (ht : 0 < t) (w545840 : t ≤ lo)
    (w605702 : 8 * N * hi ≤ lam) {μ : ℝ} (hμ : μ ∈ Set.Icc lo hi) : 1 - 1 / (4 * N) ≤ w464261 t lam μ := by
  obtain ⟨hμ1, w989617⟩ := hμ
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hhi : 0 < hi := by linarith
  have w740422 : 0 < lam := by nlinarith
  have w159613 : min 1 (μ / t) = 1 := by
    apply min_eq_left
    rw [le_div_iff₀ ht]
    linarith
  unfold w464261
  rw [w159613]
  have key : 2 * μ / lam ≤ 1 / (4 * N) := by
    rw [div_le_div_iff₀ w740422 (by positivity)]
    nlinarith
  linarith

theorem w213590 {lo hi de t lam : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (ht : 0 < t) (w545840 : t ≤ lo)
    (w605702 : lam = 2 * hi) :
    (∀ μ, hi ≤ μ → w464261 t lam μ ≤ 0) ∧ ∀ μ ∈ Set.Icc lo (hi * (1 - de)), de ≤ w464261 t lam μ := by
  have hhi : 0 < hi := hlo.trans hlh
  have hq : ∀ μ, 2 * μ / lam = μ / hi := by
    intro μ
    rw [w605702]
    field_simp
  refine ⟨fun μ hμ => ?_, fun μ hμ => ?_⟩
  · unfold w464261
    have h1 : min 1 (μ / t) ≤ 1 := min_le_left _ _
    have h2 : 1 ≤ μ / hi := by rw [le_div_iff₀ hhi]; linarith
    rw [hq]
    linarith
  · obtain ⟨hμ1, w989617⟩ := hμ
    have w159613 : min 1 (μ / t) = 1 := by
      apply min_eq_left
      rw [le_div_iff₀ ht]
      linarith
    unfold w464261
    rw [w159613, hq]
    have h2 : μ / hi ≤ 1 - de := by rw [div_le_iff₀ hhi]; linarith
    linarith

theorem w858865 {lo hi de t lam : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de) (w625360 : de ≤ 1 / 10)
    (ht : 0 < t) (w326185 : t < lam) (heq : 2 * lo * (1 / t - 1 / lam) = 1) (w605702 : 8 * hi ≤ lam) :
    (∀ μ, 0 ≤ μ → μ ≤ lo → w464261 t lam μ ≤ 0) ∧ ∀ μ ∈ Set.Icc (lo * (1 + de)) hi, de / 6 ≤ w464261 t lam μ := by
  have w740422 : 0 < lam := ht.trans w326185
  have hhi : 0 < hi := hlo.trans hlh
  have key : ∀ μ, 2 * (μ / t) - 2 * μ / lam = μ / lo := by
    intro μ
    have e1 : 2 * (μ / t) - 2 * μ / lam = μ / lo * (2 * lo * (1 / t - 1 / lam)) := by
      field_simp
    rw [e1, heq, mul_one]
  refine ⟨fun μ hμ0 hμ => ?_, fun μ hμ => ?_⟩
  · unfold w464261
    have h1 : min 1 (μ / t) ≤ μ / t := min_le_right _ _
    have h2 := key μ
    have h3 : μ / lo ≤ 1 := by rw [div_le_iff₀ hlo]; linarith
    linarith
  · obtain ⟨hμ1, w989617⟩ := hμ
    unfold w464261
    rcases le_total 1 (μ / t) with h | h
    · rw [min_eq_left h]
      have h2 : 2 * μ / lam ≤ 1 / 4 := by
        rw [div_le_iff₀ w740422]
        linarith
      linarith
    · rw [min_eq_right h]
      have h2 := key μ
      have h3 : 1 + de ≤ μ / lo := by rw [le_div_iff₀ hlo]; linarith
      linarith

theorem w785950 {t lam e : ℝ} (ht : 0 < t) (w326185 : t ≤ lam) (he : 0 ≤ e) (N i : ℕ) (μ : ℝ) :
    w825613.v872073 (w464261 t lam μ) e N i ≤ w825613.v872073 1 0 N i := by
  rcases le_total 0 (w464261 t lam μ) with hγ | hγ
  · have h1 := (w825613.w364302 hγ he N i).2
    have h2 := w847090 ht w326185 μ
    have h3 := w825613.w536109 1 0 N i
    nlinarith
  · rw [w825613.w394039 hγ he N]
    exact w825613.w536109 1 0 N i

theorem w866130 {γ e : ℝ} (hγ : γ ≤ 0) (he : 0 ≤ e) (N i : ℕ) : w825613.v872073 γ e N i = 0 := by
  rw [w825613.w394039 hγ he N]
  rfl

theorem w994905 (j : ℕ) (de e w040587 w844682 w410407 w013148 w951282 lL : ℝ) (i : ℕ) :
    Measurable fun μ => w104644 j de e w040587 w844682 w410407 w013148 w951282 lL i μ := by
  have hH := w825613.w879959 (w590280 w040587 w844682) e ((4 * j + 2) ^ 3) i
  have hU := w825613.w879959 (w590280 w410407 w013148) e ((4 * j + 2) ^ 3) i
  have hL := w825613.w879959 (w590280 w951282 lL) e ((4 * j + 2) ^ 3) i
  simp only [w104644]
  refine Measurable.max ?_ measurable_const
  refine Measurable.sub ?_ measurable_const
  refine Measurable.add (Measurable.add ?_ ?_) ?_
  · exact Measurable.min ((hH.sub measurable_const).const_mul 4) measurable_const
  · exact Measurable.min (hU.const_mul _) measurable_const
  · exact Measurable.min (hL.const_mul _) measurable_const

theorem w080851 (j : ℕ) (lo hi : ℝ) (i : ℕ) : Measurable fun μ => w683382 j lo hi i μ := by
  unfold w683382
  refine Measurable.ite ?_ measurable_const measurable_const
  by_cases hij : i < j
  · simp only [hij, true_and]
    exact measurableSet_Ioo
  · simp [hij]

theorem w705051 (j : ℕ) (lo hi : ℝ) (i : ℕ) (μ : ℝ) : 0 ≤ w683382 j lo hi i μ ∧ w683382 j lo hi i μ ≤ 1 := by
  unfold w683382
  split_ifs <;> norm_num

theorem w233579 (j : ℕ) (de e w040587 w844682 w410407 w013148 w951282 lL : ℝ) (i : ℕ) (μ : ℝ) :
    w104644 j de e w040587 w844682 w410407 w013148 w951282 lL i μ = v248192 (4 * (w825613.v872073 (w464261 w040587 w844682 μ) e ((4 * j + 2) ^ 3) i - w825613.v872073 1 0 ((4 * j + 2) ^ 3) j))
      (20 / de * w825613.v872073 (w464261 w410407 w013148 μ) e ((4 * j + 2) ^ 3) i) (20 / de * w825613.v872073 (w464261 w951282 lL μ) e ((4 * j + 2) ^ 3) i) := rfl

theorem w077192 {lo hi de e : ℝ} (j : ℕ) (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de) (w625360 : de ≤ 1 / 10)
    (he : 0 ≤ e) (w681963 : e ≤ de / (50 * ((4 * j + 2) ^ 3 : ℕ))) {w040587 w844682 w410407 w013148 w951282 lL : ℝ}
    (hH : 0 < w040587 ∧ w040587 ≤ lo ∧ 8 * ((4 * j + 2) ^ 3 : ℕ) * hi ≤ w844682) (hU : 0 < w410407 ∧ w410407 ≤ lo ∧ w013148 = 2 * hi)
    (hL : 0 < w951282 ∧ w951282 < lL ∧ 2 * lo * (1 / w951282 - 1 / lL) = 1 ∧ 8 * hi ≤ lL) :
    (∀ i μ, 0 ≤ w104644 j de e w040587 w844682 w410407 w013148 w951282 lL i μ ∧ w104644 j de e w040587 w844682 w410407 w013148 w951282 lL i μ ≤ w683382 j lo hi i μ) ∧
      (∀ i < j, ∀ μ ∈ Set.Icc (lo * (1 + de)) (hi * (1 - de)), w104644 j de e w040587 w844682 w410407 w013148 w951282 lL i μ = 1) ∧
      (∀ i, IntegrableOn (fun μ => (w104644 j de e w040587 w844682 w410407 w013148 w951282 lL i μ - w683382 j lo hi i μ) ^ 2 / μ) (Set.Ioi 0)) ∧
      ∑ i ∈ Finset.range j, ∫ μ in Set.Ioi (0 : ℝ), (w104644 j de e w040587 w844682 w410407 w013148 w951282 lL i μ - w683382 j lo hi i μ) ^ 2 / μ ≤
        3 * j * de := by
  obtain ⟨w175679, w207781, hlH⟩ := hH
  obtain ⟨htU, w500044, w898940⟩ := hU
  obtain ⟨w262778, w626373, heqL, w717807⟩ := hL
  have hhi : 0 < hi := hlo.trans hlh
  have w128625 : (0 : ℝ) < ((4 * j + 2) ^ 3 : ℕ) := by positivity
  have hN1 : (1 : ℝ) ≤ ((4 * j + 2) ^ 3 : ℕ) := by
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have w119380 : w040587 ≤ w844682 := by nlinarith
  have w723382 : w410407 ≤ w013148 := by rw [w898940]; linarith
  have hw0 : ∀ k, 0 ≤ w825613.v872073 1 0 ((4 * j + 2) ^ 3) k := fun k => w825613.w536109 1 0 _ k
  have hwa : Antitone (w825613.v872073 1 0 ((4 * j + 2) ^ 3)) := w825613.w333601 le_rfl _
  have hwq : ∀ k, w825613.v872073 1 0 ((4 * j + 2) ^ 3) k ≤ ((4 * j + 2) ^ 3 : ℕ) / 4 :=
    fun k => w825613.w948347 le_rfl le_rfl _ k
  have w291673 : ∀ i < j, 1 / 2 ≤ w825613.v872073 1 0 ((4 * j + 2) ^ 3) i - w825613.v872073 1 0 ((4 * j + 2) ^ 3) (i + 1) :=
    fun i hi => w825613.w200856 j hi
  have heN : e * ((4 * j + 2) ^ 3 : ℕ) ≤ de / 50 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 50 * ((4 * j + 2) ^ 3 : ℕ))).1 w681963
    nlinarith
  have w683426 : ∀ i μ, 0 ≤ w104644 j de e w040587 w844682 w410407 w013148 w951282 lL i μ ∧ w104644 j de e w040587 w844682 w410407 w013148 w951282 lL i μ ≤ w683382 j lo hi i μ := by
    intro i μ
    rw [w233579]
    refine ⟨w986757 _ _ _, ?_⟩
    unfold w683382
    split_ifs with hc
    · exact w944349 _ _ _
    · by_cases hij : i < j
      · have hn : μ ∉ Set.Ioo lo hi := fun h => hc ⟨hij, h⟩
        rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hn
        rcases hn with h | h
        · rcases le_total 0 μ with h0 | h0
          · have hg := (w858865 hlo hlh hde w625360 w262778 w626373 heqL w717807).1 μ h0 h
            refine w994900 _ _ ?_
            rw [w866130 hg he, mul_zero]
          · have hg := w610216 w262778 w626373.le h0
            refine w994900 _ _ ?_
            rw [w866130 (by linarith) he, mul_zero]
        · have hg := (w213590 (de := de) hlo hlh htU w500044 w898940).1 μ h
          refine w215955 _ ?_ _
          rw [w866130 hg he, mul_zero]
      · have h1 := w785950 w175679 w119380 he ((4 * j + 2) ^ 3) i μ
        have h2 : w825613.v872073 1 0 ((4 * j + 2) ^ 3) i ≤ w825613.v872073 1 0 ((4 * j + 2) ^ 3) j := hwa (not_lt.1 hij)
        refine w064326 ?_ _ _
        linarith
  have w274230 : ∀ i < j, ∀ μ ∈ Set.Icc (lo * (1 + de)) (hi * (1 - de)), w104644 j de e w040587 w844682 w410407 w013148 w951282 lL i μ = 1 := by
    intro i hij μ hμ
    obtain ⟨hμ1, w989617⟩ := hμ
    have w031484 : lo ≤ μ := by nlinarith
    have w410829 : μ ≤ hi := by nlinarith
    have hwi : 1 / 2 ≤ w825613.v872073 1 0 ((4 * j + 2) ^ 3) i := by
      have := w291673 i hij
      have := hw0 (i + 1)
      linarith
    rw [w233579]
    apply w446257
    · have hγ := w664453 (N := (4 * j + 2) ^ 3) (by positivity) hlo w175679 w207781 hlH ⟨w031484, w410829⟩
      have hq : 1 / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have w528902 : 0 ≤ w464261 w040587 w844682 μ := by linarith
      have hr := (w825613.w364302 w528902 he ((4 * j + 2) ^ 3) i).1
      have w008884 : w825613.v872073 1 0 ((4 * j + 2) ^ 3) j ≤ w825613.v872073 1 0 ((4 * j + 2) ^ 3) (i + 1) := hwa (by omega)
      have hh := w291673 i hij
      have e1 : (1 - 1 / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ))) * w825613.v872073 1 0 ((4 * j + 2) ^ 3) i ≤
          w464261 w040587 w844682 μ * w825613.v872073 1 0 ((4 * j + 2) ^ 3) i := mul_le_mul_of_nonneg_right hγ (hw0 i)
      have e2 : (1 - 1 / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ))) * w825613.v872073 1 0 ((4 * j + 2) ^ 3) i =
          w825613.v872073 1 0 ((4 * j + 2) ^ 3) i - w825613.v872073 1 0 ((4 * j + 2) ^ 3) i / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ)) := by ring
      have w694113 : w825613.v872073 1 0 ((4 * j + 2) ^ 3) i / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ)) ≤ 1 / 16 := by
        rw [div_le_iff₀ (by positivity)]
        have := hwq i
        nlinarith
      linarith
    · have hγ := (w213590 (de := de) hlo hlh htU w500044 w898940).2 μ ⟨w031484, w989617⟩
      have w528902 : 0 ≤ w464261 w410407 w013148 μ := by linarith
      have hr := (w825613.w364302 w528902 he ((4 * j + 2) ^ 3) i).1
      have e1 : de * w825613.v872073 1 0 ((4 * j + 2) ^ 3) i ≤ w464261 w410407 w013148 μ * w825613.v872073 1 0 ((4 * j + 2) ^ 3) i :=
        mul_le_mul_of_nonneg_right hγ (hw0 i)
      have e2 : de * (1 / 2) ≤ de * w825613.v872073 1 0 ((4 * j + 2) ^ 3) i := mul_le_mul_of_nonneg_left hwi hde.le
      rw [show 20 / de * w825613.v872073 (w464261 w410407 w013148 μ) e ((4 * j + 2) ^ 3) i = 20 * w825613.v872073 (w464261 w410407 w013148 μ) e ((4 * j + 2) ^ 3) i / de by ring,
        le_div_iff₀ hde]
      linarith
    · have hγ := (w858865 hlo hlh hde w625360 w262778 w626373 heqL w717807).2 μ ⟨hμ1, w410829⟩
      have w528902 : 0 ≤ w464261 w951282 lL μ := by linarith
      have hr := (w825613.w364302 w528902 he ((4 * j + 2) ^ 3) i).1
      have e1 : de / 6 * w825613.v872073 1 0 ((4 * j + 2) ^ 3) i ≤ w464261 w951282 lL μ * w825613.v872073 1 0 ((4 * j + 2) ^ 3) i :=
        mul_le_mul_of_nonneg_right hγ (hw0 i)
      have e2 : de / 6 * (1 / 2) ≤ de / 6 * w825613.v872073 1 0 ((4 * j + 2) ^ 3) i :=
        mul_le_mul_of_nonneg_left hwi (by linarith)
      rw [show 20 / de * w825613.v872073 (w464261 w951282 lL μ) e ((4 * j + 2) ^ 3) i = 20 * w825613.v872073 (w464261 w951282 lL μ) e ((4 * j + 2) ^ 3) i / de by ring,
        le_div_iff₀ hde]
      linarith
  have w176370 : ∀ i, IntegrableOn (fun μ => (w104644 j de e w040587 w844682 w410407 w013148 w951282 lL i μ - w683382 j lo hi i μ) ^ 2 / μ) (Set.Ioi 0) ∧
      ∫ μ in Set.Ioi (0 : ℝ), (w104644 j de e w040587 w844682 w410407 w013148 w951282 lL i μ - w683382 j lo hi i μ) ^ 2 / μ ≤ 3 * de := by
    intro i
    refine w668463 (f := fun μ => (w104644 j de e w040587 w844682 w410407 w013148 w951282 lL i μ - w683382 j lo hi i μ) ^ 2) hlo hlh hde w625360
      (((w994905 j de e w040587 w844682 w410407 w013148 w951282 lL i).sub (w080851 j lo hi i)).pow_const 2) ?_ ?_ ?_
    · intro μ _
      obtain ⟨h0, h1⟩ := w683426 i μ
      obtain ⟨w277002, w747348⟩ := w705051 j lo hi i μ
      have w579870 : 0 ≤ w683382 j lo hi i μ - w104644 j de e w040587 w844682 w410407 w013148 w951282 lL i μ := by linarith
      have w110546 : w683382 j lo hi i μ - w104644 j de e w040587 w844682 w410407 w013148 w951282 lL i μ ≤ 1 := by linarith
      refine ⟨sq_nonneg _, ?_⟩
      nlinarith
    · intro μ _ hμ
      have w055743 : w683382 j lo hi i μ = 0 := by
        unfold w683382
        rw [if_neg fun h => hμ h.2]
      obtain ⟨h0, h1⟩ := w683426 i μ
      rw [w055743] at h1
      show (w104644 j de e w040587 w844682 w410407 w013148 w951282 lL i μ - w683382 j lo hi i μ) ^ 2 = 0
      rw [w055743, le_antisymm h1 h0]
      norm_num
    · intro μ hμ
      obtain ⟨hμ1, w989617⟩ := hμ
      show (w104644 j de e w040587 w844682 w410407 w013148 w951282 lL i μ - w683382 j lo hi i μ) ^ 2 = 0
      by_cases hij : i < j
      · have hIoo : μ ∈ Set.Ioo lo hi := ⟨by nlinarith, by nlinarith⟩
        have hb1 : w683382 j lo hi i μ = 1 := by
          unfold w683382
          rw [if_pos ⟨hij, hIoo⟩]
        rw [hb1, w274230 i hij μ ⟨hμ1, w989617⟩]
        norm_num
      · have w055743 : w683382 j lo hi i μ = 0 := by
          unfold w683382
          rw [if_neg fun h => hij h.1]
        obtain ⟨h0, h1⟩ := w683426 i μ
        rw [w055743] at h1
        rw [w055743, le_antisymm h1 h0]
        norm_num
  refine ⟨w683426, w274230, fun i => (w176370 i).1, ?_⟩
  calc ∑ i ∈ Finset.range j, ∫ μ in Set.Ioi (0 : ℝ), (w104644 j de e w040587 w844682 w410407 w013148 w951282 lL i μ - w683382 j lo hi i μ) ^ 2 / μ
      ≤ ∑ _i ∈ Finset.range j, 3 * de := Finset.sum_le_sum fun i _ => (w176370 i).2
    _ = 3 * j * de := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

end w883580.w648824
