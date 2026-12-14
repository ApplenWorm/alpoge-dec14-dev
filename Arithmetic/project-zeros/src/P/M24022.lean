module
public import P.M63198
public import P.M28156

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w883580

variable {e : ℝ → ℝ} {η h : ℝ}

namespace w494025

theorem w698600 (hη : 0 < η) (w018422 : η ≤ 1 / 5) : Real.exp (-η) < 1 - η / 4 := by
  have h1 : 1 + η ≤ Real.exp η := by linarith [Real.add_one_le_exp η]
  have h2 : Real.exp (-η) * Real.exp η = 1 := by rw [← Real.exp_add]; simp
  have h3 : 0 < Real.exp (-η) := Real.exp_pos _
  nlinarith

end w494025

open w494025

theorem w790661 (he : w163219 η e) (hη : 0 < η) (w018422 : η ≤ 1 / 5) (hh : 0 < h) {r : ℤ}
    (hr : (w108474 η h : ℤ) < |r|) : w596920 e h r = 0 := by
  by_contra w713276
  have hs := he.supp _ w713276
  have hρ : η / h ≤ (w108474 η h : ℝ) := Nat.le_ceil _
  have h1 : ((w108474 η h : ℤ) : ℝ) + 1 ≤ |(r : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast (show (w108474 η h : ℤ) + 1 ≤ |r| by omega)
  have h2 : η < |(r : ℝ)| * h := by
    have : η / h < |(r : ℝ)| := by push_cast at h1; linarith
    rwa [div_lt_iff₀ hh] at this
  rcases le_or_gt 0 r with h0 | h0
  · have hr0 : (0 : ℝ) ≤ r := by exact_mod_cast h0
    rw [abs_of_nonneg hr0] at h2
    have h3 : Real.exp η < Real.exp (r * h) := Real.exp_lt_exp.mpr h2
    have h4 : η + 1 ≤ Real.exp η := Real.add_one_le_exp η
    linarith [hs.2]
  · have hr0 : (r : ℝ) < 0 := by exact_mod_cast h0
    rw [abs_of_neg hr0] at h2
    have h3 : Real.exp (r * h) < Real.exp (-η) := Real.exp_lt_exp.mpr (by linarith)
    linarith [hs.1, w698600       hη w018422]

namespace w494025

theorem w625562 (j₁ j₂ t : ℤ) :
    ∑ j ∈ Finset.Ico j₁ j₂, w596920 e h (t - j) = ∑ r ∈ Finset.Ioc (t - j₂) (t - j₁), w596920 e h r := by
  apply Finset.sum_nbij' (fun j => t - j) (fun r => t - r)
  · intro j hj; simp only [Finset.mem_Ico, Finset.mem_Ioc] at hj ⊢; omega
  · intro r hr; simp only [Finset.mem_Ico, Finset.mem_Ioc] at hr ⊢; omega
  · intro j _; ring
  · intro r _; ring
  · intro j _; rfl

theorem w916292 (he : w163219 η e) (hη : 0 < η) (w018422 : η ≤ 1 / 5) (hh : 0 < h) (s : Finset ℤ) :
    ∑ r ∈ s, w596920 e h r =
      ∑ r ∈ s.filter (fun r => -(w108474 η h : ℤ) ≤ r ∧ r ≤ w108474 η h), w596920 e h r := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with hr
  · rfl
  · exact w790661 he hη w018422 hh (by rw [lt_abs]; omega)

theorem w204212 (he : w163219 η e) (hη : 0 < η) (w018422 : η ≤ 1 / 5) (hh : 0 < h) (j₁ j₂ t : ℤ) :
    w879150 e η h j₁ j₂ t = (∑ r ∈ (Finset.Ioc (t - j₂) (t - j₁)).filter
      (fun r => -(w108474 η h : ℤ) ≤ r ∧ r ≤ w108474 η h), w596920 e h r) / w866209 e η h := by
  rw [w879150, w625562, w916292 he hη w018422 hh]

theorem w513904 (he : w163219 η e) : 0 ≤ w866209 e η h :=
  Finset.sum_nonneg fun _ _ => he.nonneg _

end w494025

theorem w785156 (he : w163219 η e) (hη : 0 < η) (w018422 : η ≤ 1 / 5) (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) :
    η / (50 * h) ≤ w866209 e η h := by
  set M := ⌊η / (9 * h)⌋₊ with hM
  have hX : 500 ≤ η / h := by rw [le_div_iff₀ hh]; nlinarith
  have w004267 : η / (9 * h) = η / h / 9 := by field_simp
  have w625586 : (M : ℝ) * h ≤ η / 9 := by
    have := Nat.floor_le (show 0 ≤ η / (9 * h) by positivity)
    rw [← hM] at this
    calc (M : ℝ) * h ≤ η / (9 * h) * h := by gcongr
      _ = η / 9 := by field_simp
  have w221135 : η / h / 9 < (M : ℝ) + 1 := by rw [← w004267, hM]; exact Nat.lt_floor_add_one _
  have w527056 : M ≤ w108474 η h := by
    refine (Nat.floor_le_floor ?_).trans (Nat.floor_le_ceil _)
    exact div_le_div_of_nonneg_left hη.le hh (by linarith)
  have hsub : Finset.Icc (-(M : ℤ)) M ⊆ Finset.Icc (-(w108474 η h : ℤ)) (w108474 η h) := by
    intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
  have w800715 : ∀ r ∈ Finset.Icc (-(M : ℤ)) M, (1 / 8 : ℝ) ≤ w596920 e h r := by
    intro r hr
    simp only [Finset.mem_Icc] at hr
    have hr' : |(r : ℝ)| ≤ M := by
      rw [abs_le]; constructor <;> [exact_mod_cast (show -(M : ℤ) ≤ r from hr.1); exact_mod_cast hr.2]
    have w062830 : |(r : ℝ) * h| ≤ η / 9 := by
      rw [abs_mul, abs_of_pos hh]; exact (mul_le_mul_of_nonneg_right hr' hh.le).trans w625586
    rw [abs_le] at w062830
    apply he.low
    constructor
    · linarith [Real.add_one_le_exp ((r : ℝ) * h)]
    · have h1 : Real.exp ((r : ℝ) * h) ≤ Real.exp (η / 9) := Real.exp_le_exp.mpr w062830.2
      have h2 : Real.exp (η / 9) < 1 / (1 - η / 9) :=
        Real.exp_bound_div_one_sub_of_interval' (by positivity) (by linarith)
      have h3 : 1 / (1 - η / 9) ≤ 1 + η / 8 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
  have hcard : ((Finset.Icc (-(M : ℤ)) M).card : ℝ) = 2 * M + 1 := by
    rw [Int.card_Icc]
    have : (M + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
    rw [this]; push_cast; ring
  calc η / (50 * h) = η / h / 50 := by field_simp
    _ ≤ (2 * M + 1) * (1 / 8) := by nlinarith
    _ = ((Finset.Icc (-(M : ℤ)) M).card : ℝ) * (1 / 8) := by rw [hcard]
    _ ≤ ∑ r ∈ Finset.Icc (-(M : ℤ)) M, w596920 e h r := by
        rw [← nsmul_eq_mul]; exact Finset.card_nsmul_le_sum _ _ _ w800715
    _ ≤ w866209 e η h :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => he.nonneg _

theorem w693262 {j₁ j₂ j₃ : ℤ} (h₁₂ : j₁ ≤ j₂) (h₂₃ : j₂ ≤ j₃) (t : ℤ) :
    w879150 e η h j₁ j₂ t + w879150 e η h j₂ j₃ t = w879150 e η h j₁ j₃ t := by
  rw [w879150, w879150, w879150, ← add_div, ← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive j₁ j₂ j₃),
    Finset.Ico_union_Ico_eq_Ico h₁₂ h₂₃]

theorem w593828 (he : w163219 η e) (hη : 0 < η) (w018422 : η ≤ 1 / 5) (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100)
    (j₁ j₂ t : ℤ) : w879150 e η h j₁ j₂ t ∈ Set.Icc 0 1 := by
  have hS : 0 < w866209 e η h := lt_of_lt_of_le (by positivity) (w785156 he hη w018422 hh hh')
  rw [w204212 he hη w018422 hh]
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => he.nonneg _) hS.le
  · rw [div_le_one hS, w866209]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hr ⊢; omega
    · intro _ _ _; exact he.nonneg _

theorem w712387 (he : w163219 η e) (hη : 0 < η) (w018422 : η ≤ 1 / 5) (hh : 0 < h) {j₁ j₂ t : ℤ}
    (ht : t ∉ Set.Ico (j₁ - w108474 η h) (j₂ + w108474 η h)) : w879150 e η h j₁ j₂ t = 0 := by
  rw [w204212 he hη w018422 hh]
  rw [Set.mem_Ico] at ht
  have : (Finset.Ioc (t - j₂) (t - j₁)).filter (fun r => -(w108474 η h : ℤ) ≤ r ∧ r ≤ w108474 η h) = ∅ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
  rw [this, Finset.sum_empty, zero_div]

theorem w309866 (he : w163219 η e) (hη : 0 < η) (w018422 : η ≤ 1 / 5) (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100)
    {j₁ j₂ t : ℤ} (ht : t ∈ Set.Ico (j₁ + w108474 η h) (j₂ - w108474 η h)) :
    w879150 e η h j₁ j₂ t = 1 := by
  have hS : 0 < w866209 e η h := lt_of_lt_of_le (by positivity) (w785156 he hη w018422 hh hh')
  rw [w204212 he hη w018422 hh]
  rw [Set.mem_Ico] at ht
  have : (Finset.Ioc (t - j₂) (t - j₁)).filter (fun r => -(w108474 η h : ℤ) ≤ r ∧ r ≤ w108474 η h) =
      Finset.Icc (-(w108474 η h : ℤ)) (w108474 η h) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [this]
  exact div_self hS.ne'

theorem w048610 (he : w163219 η e) (hη : 0 < η) (w018422 : η ≤ 1 / 5) (hh : 0 < h) (j₁ j₂ : ℤ) :
    MonotoneOn (w879150 e η h j₁ j₂) (Set.Iic (j₂ - w108474 η h - 1)) := by
  intro t _ t' ht' htt'
  simp only [Set.mem_Iic] at ht'
  rw [w204212 he hη w018422 hh, w204212 he hη w018422 hh]
  apply div_le_div_of_nonneg_right _ (w513904 he)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr; simp only [Finset.mem_filter, Finset.mem_Ioc] at hr ⊢; omega
  · intro _ _ _; exact he.nonneg _

theorem w935034 (he : w163219 η e) (hη : 0 < η) (w018422 : η ≤ 1 / 5) (hh : 0 < h) (j₁ j₂ : ℤ) :
    AntitoneOn (w879150 e η h j₁ j₂) (Set.Ici (j₁ + w108474 η h)) := by
  intro t ht t' _ htt'
  simp only [Set.mem_Ici] at ht
  rw [w204212 he hη w018422 hh, w204212 he hη w018422 hh]
  apply div_le_div_of_nonneg_right _ (w513904 he)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr; simp only [Finset.mem_filter, Finset.mem_Ioc] at hr ⊢; omega
  · intro _ _ _; exact he.nonneg _

theorem w522313 (he : w163219 η e) (hη : 0 < η) (w018422 : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {β μ : ℝ} (hβ : 0 < β) {t j : ℤ}
    (hμ : μ ∈ Set.Icc (β * Real.exp (t * h)) (β * Real.exp ((t + 1) * h))) :
    |e (μ / (β * Real.exp (j * h))) - w596920 e h (t - j)| ≤ 5 * h / η :=
  w123121.w933002 he hη w018422 hh hh' hβ hμ

theorem w959121 (he : w163219 η e) (hη : 0 < η) (w018422 : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {β : ℝ} (hβ : 0 < β) (j₁ j₂ : ℤ) :
    ∑ j ∈ Finset.Ico j₁ j₂, β * Real.exp (j * h) * (∫ x, e x) / w866209 e η h ≤
      (∫ μ, w725566 e η h β j₁ j₂ μ) + 500 * (β * Real.exp ((j₂ + w108474 η h) * h)) * h / η ^ 2 :=
  w123121.w660287 he hη w018422 hh hh' hβ j₁ j₂

theorem w015954 (he : w163219 η e) (hη : 0 < η) (w018422 : η ≤ 1 / 5) (hh : 0 < h)
    (hh' : h ≤ η ^ 2 / 100) {β : ℝ} (hβ : 0 < β) (j₁ j₂ : ℤ) :
    ∑ j ∈ Finset.Ico j₁ j₂, β * Real.exp (j * h) / w866209 e η h ≤
      100 * (β * Real.exp ((j₂ + w108474 η h) * h)) / η :=
  w123121.w091187 he hη w018422 hh hh' hβ j₁ j₂

end w883580
