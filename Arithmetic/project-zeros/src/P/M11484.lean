module
public import P.M83858
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import P.M49919

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace w920300.Filter

def w226063 (t : ℝ) : ℝ := Int.fract t * (1 - Int.fract t) / 2

private lemma w236650 : w226063 = w318333.w169351 := rfl

private lemma w974599 : A 0 = 2 / 5 ∧ A 1 = 2 / 5 ∧ A 2 = 1 / 5 := by
  simp [A]

private lemma w768728 (u : Fin 3) : 0 < A u ∧ A u ≤ 2 / 5 := by
  obtain ⟨h0, h1, h2⟩ := w974599
  fin_cases u <;> simp [h0, h1, h2] <;> norm_num

private lemma w362701 (x : ℝ) (v : Fin 3) : ev x v = 1 + (∑ u, ⌊A u / x⌋ - ⌊A v / x⌋) := by
  unfold ev
  rw [← Finset.add_sum_erase Finset.univ (fun u => ⌊A u / x⌋) (Finset.mem_univ v)]
  ring

private lemma w019365 (x : ℝ) :
    ev x 0 = 1 + ⌊(2 / 5 : ℝ) / x⌋ + ⌊(1 / 5 : ℝ) / x⌋ ∧
      ev x 1 = 1 + ⌊(2 / 5 : ℝ) / x⌋ + ⌊(1 / 5 : ℝ) / x⌋ ∧
      ev x 2 = 1 + ⌊(2 / 5 : ℝ) / x⌋ + ⌊(2 / 5 : ℝ) / x⌋ := by
  obtain ⟨h0, h1, h2⟩ := w974599
  refine ⟨?_, ?_, ?_⟩ <;> rw [w362701, Fin.sum_univ_three, h0, h1, h2] <;> simp <;> ring

theorem w920148 (x : ℝ) : ∑ v, ev x v = 2 * ∑ v, ⌊A v / x⌋ + 3 := by
  simp only [w362701, Fin.sum_univ_three]
  ring

theorem w765629 (x : ℝ) : Odd (∑ v, ev x v) := by
  rw [w920148]
  exact ⟨∑ v, ⌊A v / x⌋ + 1, by ring⟩

theorem w103942 {x : ℝ} (hx : 0 < x) {v v' : Fin 3} (h : v ≠ v') :
    ∑ u, ⌊A u / x⌋ + 1 < ev x v + ev x v' := by
  have hnn : ∀ u, 0 ≤ ⌊A u / x⌋ := fun u =>
    Int.floor_nonneg.mpr (div_nonneg (w768728 u).1.le hx.le)
  have w286148 : ⌊A v / x⌋ + ⌊A v' / x⌋ ≤ ∑ u, ⌊A u / x⌋ := by
    rw [← Finset.sum_pair (f := fun u => ⌊A u / x⌋) h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun u _ _ => hnn u)
  rw [w362701, w362701]
  linarith

theorem w544397 (x : ℝ) : 0 ≤ v593690 x := by
  unfold v593690
  exact div_nonneg (le_max_left _ _) (by norm_num)

theorem w022027 {x : ℝ} (hx : 0 ≤ x) : v593690 x ≤ x / 2 := by
  unfold v593690
  have hs : 0 ≤ ∑ v, |v599770 v - (ev x v : ℝ) * x| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have : max 0 (x - ∑ v, |v599770 v - (ev x v : ℝ) * x|) ≤ x := max_le hx (by linarith)
  linarith

private lemma v427070 {x : ℝ} (hx : 2 / 5 < x) (u : Fin 3) : ⌊A u / x⌋ = 0 := by
  obtain ⟨h0, h1⟩ := w768728 u
  exact Int.floor_eq_zero_iff.mpr
    ⟨div_nonneg h0.le (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

theorem w954274 {x : ℝ} (hx : 2 / 5 < x) (v : Fin 3) : ev x v = 1 := by
  rw [w362701]
  simp [v427070 hx]

private lemma w364668 {x : ℝ} (hx : 2 / 5 < x) :
    v593690 x = max 0 (x - (2 * |3 / 5 - x| + |4 / 5 - x|)) / 2 := by
  obtain ⟨h0, h1, h2⟩ := w974599
  unfold v593690
  simp only [Fin.sum_univ_three, w954274 hx, v599770, h0, h1, h2]
  norm_num
  ring_nf

theorem w398096 {x : ℝ} (hx : 1 ≤ x) : v593690 x = 0 := by
  rw [w364668 (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
    max_eq_left (by linarith)]
  simp

theorem w394879 {x : ℝ} (h₁ : 2 / 5 < x) (h₂ : x ≤ 1 / 2) : v593690 x = 0 := by
  rw [w364668 h₁, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
    max_eq_left (by linarith)]
  simp

theorem w176579 {x : ℝ} (hx : 2 / 5 < x) (h : 0 < v593690 x) : 1 / 2 < x ∧ x < 1 := by
  constructor
  · by_contra h'
    rw [w394879 hx (not_lt.mp h')] at h
    exact lt_irrefl _ h
  · by_contra h'
    rw [w398096 (not_lt.mp h')] at h
    exact lt_irrefl _ h

private lemma w527703 (y : ℝ) : ⌊y⌋ = ⌊2 * y⌋ / 2 := by
  have h1 := Int.floor_le (2 * y)
  have h2 := Int.lt_floor_add_one (2 * y)
  have w087246 : 2 * (⌊2 * y⌋ / 2) ≤ ⌊2 * y⌋ := by omega
  have w105579 : ⌊2 * y⌋ ≤ 2 * (⌊2 * y⌋ / 2) + 1 := by omega
  have r1 : ((2 * (⌊2 * y⌋ / 2) : ℤ) : ℝ) ≤ ⌊2 * y⌋ := by exact_mod_cast w087246
  have r2 : ((⌊2 * y⌋ : ℤ) : ℝ) ≤ ((2 * (⌊2 * y⌋ / 2) + 1 : ℤ) : ℝ) := by exact_mod_cast w105579
  push_cast at r1 r2
  rw [Int.floor_eq_iff]
  constructor <;> linarith

theorem w220289 {ε : ℝ} (hε : 0 < ε) :
    ((fun x => ev x) '' Set.Ioc ε 1).Finite ∧
      ((((fun x => ev x) '' Set.Ioc ε 1).ncard : ℕ) : ℝ) ≤ 10 / ε := by
  set M : ℤ := ⌊(2 / 5 : ℝ) / ε⌋ with hM
  set g : ℤ → Fin 3 → ℤ := fun a => ![1 + a + a / 2, 1 + a + a / 2, 1 + a + a] with hg
  have hsub : (fun x => ev x) '' Set.Ioc ε 1 ⊆ (((Finset.Icc 0 M).image g : Finset _) : Set _) := by
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : 0 < x := hε.trans hx.1
    rw [Finset.coe_image]
    refine ⟨⌊(2 / 5 : ℝ) / x⌋, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨?_, ?_⟩), ?_⟩
    · exact Int.floor_nonneg.mpr (by positivity)
    · exact Int.floor_mono (div_le_div_of_nonneg_left (by norm_num) hε hx.1.le)
    · obtain ⟨e0, e1, e2⟩ := w019365 x
      have hb : ⌊(1 / 5 : ℝ) / x⌋ = ⌊(2 / 5 : ℝ) / x⌋ / 2 := by
        rw [w527703 ((1 / 5 : ℝ) / x), show 2 * ((1 / 5 : ℝ) / x) = (2 / 5) / x by ring]
      rw [hb] at e0 e1
      funext v
      fin_cases v <;> simp [hg, e0, e1, e2]
  have hfin := ((Finset.Icc 0 M).image g).finite_toSet
  refine ⟨hfin.subset hsub, ?_⟩
  rcases lt_or_ge ε 1 with h1 | h1
  · have hc := ((Set.ncard_le_ncard hsub hfin).trans (le_of_eq (Set.ncard_coe_finset _))).trans
      Finset.card_image_le
    rw [Int.card_Icc, sub_zero] at hc
    have w646646 : 0 ≤ M := Int.floor_nonneg.mpr (by positivity)
    have w625586 : (M : ℝ) ≤ (2 / 5) / ε := Int.floor_le _
    have hcast : (((M + 1).toNat : ℕ) : ℝ) = M + 1 := by
      have := Int.toNat_of_nonneg (show 0 ≤ M + 1 by omega)
      exact_mod_cast this
    have hc' : ((((fun x => ev x) '' Set.Ioc ε 1).ncard : ℕ) : ℝ) ≤ (((M + 1).toNat : ℕ) : ℝ) := by
      exact_mod_cast hc
    rw [hcast] at hc'
    have w754179 : (2 / 5) / ε + 1 ≤ 10 / ε := by
      rw [div_add_one hε.ne', div_le_div_iff_of_pos_right hε]
      linarith
    linarith
  · rw [Set.Ioc_eq_empty (not_lt.mpr h1), Set.image_empty, Set.ncard_empty]
    simp only [Nat.cast_zero]
    positivity

theorem w141992 {x : ℝ} (hx : 0 < x) :
    v593690 x = x * (2 * w226063 (2 * (1 / (5 * x))) + w226063 (1 / (5 * x)) + w226063 (5 * (1 / (5 * x))) -
      2 * w226063 (3 * (1 / (5 * x))) - w226063 (4 * (1 / (5 * x)))) := by
  set y := 1 / (5 * x) with hy
  have ha : (2 / 5 : ℝ) / x = 2 * y := by rw [hy]; field_simp
  have hb : (1 / 5 : ℝ) / x = y := by rw [hy]; field_simp
  have key : ∀ c m : ℝ, |c - m * x| = x * |c * (5 * y) - m| := by
    intro c m
    rw [show c - m * x = x * (c * (5 * y) - m) by rw [hy]; field_simp, abs_mul,
      abs_of_pos hx]
  have fac : ∀ p q r : ℝ,
      max 0 (x - (x * p + x * q + x * r)) / 2 = x * (max 0 (1 - p - q - r) / 2) := by
    intro p q r
    have h := mul_max_of_nonneg (0 : ℝ) (1 - p - q - r) hx.le
    rw [mul_zero] at h
    rw [show x - (x * p + x * q + x * r) = x * (1 - p - q - r) by ring, ← h]
    ring
  obtain ⟨e0, e1, e2⟩ := w019365 x
  obtain ⟨h0, h1, h2⟩ := w974599
  rw [w236650, ← w318333.w783076 y]
  unfold v593690
  simp only [Fin.sum_univ_three, e0, e1, e2, v599770, h0, h1, h2, ha, hb, key, fac]
  congr 3
  push_cast
  ring_nf

private def w468471 (x : ℝ) : ℝ :=
  2 * w226063 (2 * (1 / (5 * x))) + w226063 (1 / (5 * x)) + w226063 (5 * (1 / (5 * x))) -
    2 * w226063 (3 * (1 / (5 * x))) - w226063 (4 * (1 / (5 * x)))

private lemma w264308 : w226063 0 = 0 := by
  simp [w226063]

private lemma w029860 {x : ℝ} (hx : 0 ≤ x) : v593690 x / x = w468471 x := by
  rcases hx.eq_or_lt with h | h
  · subst h
    simp [w468471, w264308]
  · rw [w141992 h, w468471]
    field_simp

private lemma w895056 : w468471 = fun x => 2 * w318333.w169351 (2 / 5 / x) + w318333.w169351 (1 / 5 / x) +
    w318333.w169351 (1 / x) - 2 * w318333.w169351 (3 / 5 / x) - w318333.w169351 (4 / 5 / x) := by
  funext x
  unfold w468471
  rw [w236650, show 2 * (1 / (5 * x)) = 2 / 5 / x by ring, show 5 * (1 / (5 * x)) = 1 / x by ring,
    show 3 * (1 / (5 * x)) = 3 / 5 / x by ring, show 4 * (1 / (5 * x)) = 4 / 5 / x by ring,
    show 1 / (5 * x) = 1 / 5 / x by ring]

private lemma w668090 (a b : ℝ) : IntervalIntegrable w468471 volume a b := by
  rw [w895056]
  exact (((((w318333.w036090 _ a b).const_mul 2).add (w318333.w036090 _ a b)).add (w318333.w036090 _ a b)).sub
    ((w318333.w036090 _ a b).const_mul 2)).sub (w318333.w036090 _ a b)

private lemma w523045 : ∫ x in (0 : ℝ)..1, w468471 x = w868153 := by
  rw [w895056]
  simp only
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · rw [w318333.w191764 (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num),
      w318333.w191764 (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num),
      w318333.w191764 (by norm_num : (0 : ℝ) < 1) le_rfl,
      w318333.w191764 (by norm_num : (0 : ℝ) < 3 / 5) (by norm_num),
      w318333.w191764 (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num)]
    obtain ⟨h0, h1, h2⟩ := w974599
    simp only [w868153, v599770, Fin.sum_univ_three, h0, h1, h2, Real.log_one]
    norm_num
    ring
  all_goals first
    | exact w318333.w036090 _ _ _
    | exact (w318333.w036090 _ _ _).const_mul 2
    | exact (((w318333.w036090 _ _ _).const_mul 2).add (w318333.w036090 _ _ _)).add (w318333.w036090 _ _ _)
    | exact ((((w318333.w036090 _ _ _).const_mul 2).add (w318333.w036090 _ _ _)).add (w318333.w036090 _ _ _)).sub
        ((w318333.w036090 _ _ _).const_mul 2)
    | exact ((w318333.w036090 _ _ _).const_mul 2).add (w318333.w036090 _ _ _)

theorem w879971 {ε : ℝ} (hε : 0 < ε) : w868153 - ε ≤ ∫ x in Set.Ioc ε 1, v593690 x / x := by
  have w254759 : (0 : ℝ) ≤ 1 := zero_le_one
  have hfe : Set.EqOn (fun x => v593690 x / x) w468471 (Set.uIcc 0 1) := fun x hx => by
    rw [Set.uIcc_of_le w254759] at hx
    exact w029860 hx.1
  have hI : ∫ x in (0 : ℝ)..1, v593690 x / x = w868153 := by
    rw [intervalIntegral.integral_congr hfe, w523045]
  have hint : IntervalIntegrable (fun x => v593690 x / x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le w254759]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le w254759).mp (w668090 0 1)).congr_fun
      (fun x hx => (w029860 hx.1.le).symm) measurableSet_Ioc
  have w700477 : ∀ x : ℝ, 0 ≤ x → v593690 x / x ≤ 1 / 2 := fun x hx => by
    rcases hx.eq_or_lt with h | h
    · subst h
      simp
    · rw [div_le_iff₀ h]
      linarith [w022027 h.le]
  have hnn : ∀ x : ℝ, 0 ≤ x → 0 ≤ v593690 x / x := fun x hx => div_nonneg (w544397 x) hx
  rcases lt_or_ge ε 1 with h1 | h1
  · rw [← intervalIntegral.integral_of_le h1.le]
    have w582384 : ε ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le w254759]
      exact ⟨hε.le, h1.le⟩
    have w802658 := hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc w582384)
    have hi1 := hint.mono_set (Set.uIcc_subset_uIcc w582384 Set.right_mem_uIcc)
    have w081924 := intervalIntegral.integral_add_adjacent_intervals w802658 hi1
    have htail : ∫ x in (0 : ℝ)..ε, v593690 x / x ≤ ε / 2 := by
      have := intervalIntegral.integral_mono_on hε.le w802658 intervalIntegrable_const
        (fun x hx => w700477 x hx.1)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    linarith
  · have hz : 0 ≤ ∫ x in Set.Ioc ε 1, v593690 x / x :=
      setIntegral_nonneg measurableSet_Ioc (fun x hx => hnn x (by linarith [hx.1]))
    have hg : w868153 ≤ 1 / 2 := by
      have := intervalIntegral.integral_mono_on w254759 hint intervalIntegrable_const
        (fun x hx => w700477 x hx.1)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    linarith

end w920300.Filter
