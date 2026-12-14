module
public import P.M31058

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace w883580

open w883580.v088177

section
variable {κ : ℕ} {ω : v052466} {g : w566519} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA w563421 : ℕ → ℕ}

theorem w820972 (A α : ℕ) (x : ℝ) : 0 ≤ v117186 A α x ∧ v117186 A α x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩

theorem w469898 (A α : ℕ) : v117186 A α 0 = 0 := by
  unfold v117186
  have : (A : ℝ) * 0 - α ≤ 0 := by simp
  rw [max_eq_right this, min_eq_right zero_le_one]

theorem w543888 (g : w566519) (L : ℕ) : 0 < g.w274817 L := by
  unfold w566519.w274817 w566519.w400052
  exact mul_pos g.w751549 (Real.exp_pos _)

theorem w925321 (hR : w264242 κ ω g L m h k Y ℓ S G wd)
    (hT : w760944 g L m (2 ^ h) k wd r iA w563421) (hE : w878463 g L m h ℓ wd iA w563421)
    (α a : Fin (2 ^ h)) :
    w649739 hT ℓ α a 0 ≤ ∫ μ in Set.Ioi (g.w274817 L),
      (v117186 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (w794037 g L m ℓ wd μ) -
        if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ := by
  have hj := w543888 g L
  set Q : ℝ → ℝ := fun μ => (v117186 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (w794037 g L m ℓ wd μ) -
      if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ with hQ
  set F : ℝ → ℝ := fun μ =>
    ((w085832 m (2 ^ h) k wd (r α) (w794037 g L m ℓ wd) (w347701 hT α a α.isLt) α a 0 μ : ℝ) -
      ((w347701 hT α a α.isLt).w114037 (iA α) 0 μ : ℝ)) ^ 2 / μ with hF
  have w304552 : 2 ≤ m := by
    have w911673 := hR.m_ge
    have : (2 : ℝ) ≤ m := le_trans (by norm_num) w911673
    exact_mod_cast this
  have hℓ : 1 ≤ ℓ := le_trans (by norm_num) hR.w378657
  have w721472 : 0 < wd := hT.w529570
  have w800715 : ∫ μ in Set.Ioi (0 : ℝ), F μ = ∫ μ in Set.Ioi (g.w274817 L), F μ := by
    have e1 : ∫ μ in Set.Ioi (0 : ℝ), F μ = ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioi (g.w274817 L)).indicator F μ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro μ hμ
      by_cases w257032 : g.w274817 L < μ
      · rw [Set.indicator_of_mem (Set.mem_Ioi.2 w257032)]
      · rw [Set.indicator_of_notMem (fun h' => w257032 (Set.mem_Ioi.1 h'))]
        simp only [hF]
        rw [w417525 hR hT hE α a 0 hμ (not_lt.1 w257032)]
        simp
    rw [e1, setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.2 (Set.Ioi_subset_Ioi hj.le)]
  set R : ℝ := max (2 * ((m : ℝ) * wd)) (g.β * Real.exp (iA α * g.η)) with hR'
  have w984092 : ∀ μ, R < μ → Q μ = 0 := by
    intro μ hμ
    have h1 : 2 * ((m : ℝ) * wd) < μ := lt_of_le_of_lt (le_max_left _ _) hμ
    have h2 : ¬ μ ≤ g.β * Real.exp (iA α * g.η) := not_le.2 (lt_of_le_of_lt (le_max_right _ _) hμ)
    simp only [hQ, w485285 w304552 hℓ w721472 h1, w469898, if_neg h2]
    simp
  have w095950 : Measurable Q := by
    have hφ := w080415 g L m ℓ wd
    have w681908 : Measurable fun μ => v117186 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (w794037 g L m ℓ wd μ) := by
      unfold v117186
      fun_prop
    have hind : Measurable fun μ : ℝ => if μ ≤ g.β * Real.exp (iA α * g.η) then (1 : ℝ) else 0 :=
      Measurable.ite measurableSet_Iic measurable_const measurable_const
    exact ((w681908.sub hind).pow_const 2).div measurable_id
  have w153896 : IntegrableOn Q (Set.Ioi (g.w274817 L)) := by
    have w380164 : g.w274817 L ≤ R := by
      have e1 : g.w274817 L ≤ 2 * ((m : ℝ) * wd) := by
        have hw := hR.w622578
        have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
        have hp : (1 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) := one_le_pow₀ hm1
        have e0 : g.w274817 L ≤ wd := le_trans (le_mul_of_one_le_right hj.le hp) hw
        nlinarith
      exact le_trans e1 (le_max_left _ _)
    rw [← Set.Ioc_union_Ioi_eq_Ioi w380164]
    refine IntegrableOn.union ?_ ?_
    · refine Measure.integrableOn_of_bounded (M := (g.w274817 L)⁻¹) ?_ w095950.aestronglyMeasurable ?_
      · rw [Real.volume_Ioc]
        exact ENNReal.ofReal_ne_top
      · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
        have hμ0 : 0 < μ := lt_trans hj hμ.1
        have hl := w820972 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (w794037 g L m ℓ wd μ)
        have hsq : (v117186 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (w794037 g L m ℓ wd μ) -
            if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 ≤ 1 := by
          split_ifs <;> nlinarith [hl.1, hl.2]
        have w398051 : 0 ≤ Q μ := div_nonneg (sq_nonneg _) hμ0.le
        rw [Real.norm_eq_abs, abs_of_nonneg w398051]
        calc Q μ ≤ 1 / μ := div_le_div_of_nonneg_right hsq hμ0.le
          _ ≤ (g.w274817 L)⁻¹ := by
            rw [one_div]
            exact inv_anti₀ hj hμ.1.le
    · refine (integrableOn_zero).congr_fun (fun μ hμ => (w984092 μ hμ).symm) measurableSet_Ioi
  rw [show w649739 hT ℓ α a 0 = ∫ μ in Set.Ioi (0 : ℝ), F μ from rfl, w800715]
  refine integral_mono_of_nonneg ?_ w153896 ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    exact div_nonneg (sq_nonneg _) (lt_trans hj hμ).le
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : 0 < μ := lt_trans hj hμ
    exact div_le_div_of_nonneg_right (w255297 hR hT hE α a hμ) hμ0.le

theorem w755809 (hR : w264242 κ ω g L m h k Y ℓ S G wd) :
    (2 : ℝ) ^ h * (2 + 2 * (2 : ℝ) ^ h * g.η) +
        (2 : ℝ) ^ h * (m * (Real.log ((m : ℝ) * wd / g.w274817 L) + 1) +
          (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3)) ≤
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hm
  have hA : (m : ℝ) ^ 6 ≤ 2 ^ h := hR.w904357
  have hA2 : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := hR.w349825
  have hη : g.η ≤ ((m : ℝ) ^ 40)⁻¹ := hR.w551512
  have w458178 : 0 < g.η := g.w890138
  have hX : Real.log ((m : ℝ) * wd / g.w274817 L) ≤ (m : ℝ) / 24 := hR.w311640
  have w341115 : (2 : ℝ) ≤ (m : ℝ) ^ 34 :=
    le_trans (le_trans (by norm_num) hm) (le_self_pow₀ (by linarith) (by norm_num))
  have w462571 : 2 * (m : ℝ) ^ 6 * ((m : ℝ) ^ 40)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    have e : (m : ℝ) ^ 40 = (m : ℝ) ^ 34 * (m : ℝ) ^ 6 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right w341115 (by positivity)
  have w304552 : (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ h * ((m : ℝ) ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc (m : ℝ) ^ 2 * (m : ℝ) ^ 4 = (m : ℝ) ^ 6 := by ring
      _ ≤ 2 ^ h := hA
  generalize (2 : ℝ) ^ h = A at *
  generalize Real.log ((m : ℝ) * wd / g.w274817 L) = X at *
  have w921895 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have w273629 : A * g.η ≤ 1 :=
    le_trans (mul_le_mul hA2 hη w458178.le (by positivity)) w462571
  have w513319 : 0 ≤ A * g.η := by positivity
  have h1 : A * g.η * ((m : ℝ) / 8 + 3) ≤ (m : ℝ) / 8 + 3 := by
    have : 0 ≤ (m : ℝ) / 8 + 3 := by positivity
    nlinarith
  have hXm : (m : ℝ) * (X + 1) ≤ m * ((m : ℝ) / 24 + 1) := mul_le_mul_of_nonneg_left (by linarith) hm0.le
  have w660186 : 2 + 2 * A * g.η + ((m : ℝ) * (X + 1) + A * g.η * ((m : ℝ) / 8 + 3)) ≤ (m : ℝ) ^ 2 / 2 := by
    nlinarith
  calc A * (2 + 2 * A * g.η) + A * (m * (X + 1) + A * g.η * ((m : ℝ) / 8 + 3))
      = A * (2 + 2 * A * g.η + ((m : ℝ) * (X + 1) + A * g.η * ((m : ℝ) / 8 + 3))) := by ring
    _ ≤ A * ((m : ℝ) ^ 2 / 2) := mul_le_mul_of_nonneg_left w660186 w921895.le
    _ ≤ A * (A * ((m : ℝ) ^ 4)⁻¹ / 2) := by
        apply mul_le_mul_of_nonneg_left _ w921895.le
        linarith
    _ = A ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by ring

theorem w327157 (hR : w264242 κ ω g L m h k Y ℓ S G wd)
    (hT : w760944 g L m (2 ^ h) k wd r iA w563421) (hE : w878463 g L m h ℓ wd iA w563421) :
    ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.range (2 * m),
        ∫ μ in Set.Ioi (0 : ℝ),
          ((w085832 m (2 ^ h) k wd (r α) (w794037 g L m ℓ wd) (w347701 hT α a α.isLt) α a d μ : ℝ) -
            ((w347701 hT α a α.isLt).w114037 (iA α) d μ : ℝ)) ^ 2 / μ ≤
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
  change ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.range (2 * m), w649739 hT ℓ α a d ≤ _
  have hm : 0 < 2 * m := by
    have w911673 := hR.m_ge
    have : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) w911673
    exact Nat.mul_pos (by norm_num) (by exact_mod_cast this)
  have hsplit : ∀ α a, ∑ d ∈ Finset.range (2 * m), w649739 hT ℓ α a d =
      w649739 hT ℓ α a 0 + ∑ d ∈ Finset.Ico 1 (2 * m), w649739 hT ℓ α a d := by
    intro α a
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h0 : ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), w649739 hT ℓ α a 0 ≤
      (2 : ℝ) ^ h * (2 + 2 * (2 : ℝ) ^ h * g.η) := by
    have w107963 := hE.2.2.2.1
    push_cast at w107963
    calc ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), w649739 hT ℓ α a 0
        ≤ ∑ α : Fin (2 ^ h), ∑ _a : Fin (2 ^ h), ∫ μ in Set.Ioi (g.w274817 L),
            (v117186 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (w794037 g L m ℓ wd μ) -
              if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ :=
          Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun a _ => w925321 hR hT hE α a
      _ = (2 : ℝ) ^ h * ∑ α ∈ Finset.range (2 ^ h), ∫ μ in Set.Ioi (g.w274817 L),
            (v117186 (2 ^ h) (2 ^ h - 1 - α) (w794037 g L m ℓ wd μ) -
              if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← Finset.mul_sum]
          push_cast
          congr 1
          exact Fin.sum_univ_eq_sum_range (fun α => ∫ μ in Set.Ioi (g.w274817 L),
            (v117186 (2 ^ h) (2 ^ h - 1 - α) (w794037 g L m ℓ wd μ) -
              if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ) (2 ^ h)
      _ ≤ (2 : ℝ) ^ h * (2 + 2 * (2 : ℝ) ^ h * g.η) :=
          mul_le_mul_of_nonneg_left w107963 (by positivity)
  have h1 : ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), w649739 hT ℓ α a d ≤
      (2 : ℝ) ^ h * (m * (Real.log ((m : ℝ) * wd / g.w274817 L) + 1) +
        (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3)) := by
    calc _ ≤ ∑ _α : Fin (2 ^ h), (m * (Real.log ((m : ℝ) * wd / g.w274817 L) + 1) +
          (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3)) :=
          Finset.sum_le_sum fun α _ => w121339 hR hT hE α
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  exact (add_le_add h0 h1).trans (w755809 hR)

end

end w883580
