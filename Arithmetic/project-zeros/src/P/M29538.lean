module

public import P.M09698
public import P.M40442
public import P.M91997
public import P.M70164
public import P.M30320
public import P.M41127
public import P.M38826
public import P.M70864
public import P.M48550
public import P.M73837
public import P.M74183
public import P.M50030
public import P.M59847

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w125510

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

private theorem w458670 {g : w566519} {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.w158275 i) (h' : μ ∈ g.w158275 i') : i = i' := by
  simp only [w566519.w158275, Set.mem_Ioc] at h h'
  have hβ := g.w751549
  have hη := g.w890138
  by_contra w713276
  rcases Nat.lt_or_gt_of_ne w713276 with hlt | hlt
  · have hle : ((i : ℝ) + 1) * g.η ≤ (i' : ℝ) * g.η := by
      have : (i : ℝ) + 1 ≤ i' := by exact_mod_cast hlt
      nlinarith
    have := Real.exp_le_exp.2 hle
    nlinarith [h.2, h'.1]
  · have hle : ((i' : ℝ) + 1) * g.η ≤ (i : ℝ) * g.η := by
      have : (i' : ℝ) + 1 ≤ i := by exact_mod_cast hlt
      nlinarith
    have := Real.exp_le_exp.2 hle
    nlinarith [h'.2, h.1]

private theorem w065870 {g : w566519} {κ m : ℕ} {i₀ kl w202795 : ℕ} (α : w536022 κ m) (j : ℕ) {i : ℕ} {μ : ℝ}
    (hμ : μ ∈ g.w158275 i) :
    w437361 g i₀ kl w202795 α j μ = if i ∈ Finset.Ico (i₀ - kl) (i₀ + w202795) ∧
      ((i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m)) then 1 else 0 := by
  unfold w437361
  by_cases hi : i ∈ Finset.Ico (i₀ - kl) (i₀ + w202795)
  · rw [Finset.sum_eq_single_of_mem i hi]
    · by_cases hc : (i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m)
      · rw [if_pos hc, if_pos ⟨hi, hc⟩, Set.indicator_of_mem hμ]; rfl
      · rw [if_neg hc, if_neg (fun h => hc h.2)]
    · intro b _ hb
      split_ifs
      · exact Set.indicator_of_notMem (fun h => hb (w458670 h hμ)) _
      · rfl
  · rw [if_neg (fun h => hi h.1)]
    refine Finset.sum_eq_zero (fun b hb => ?_)
    split_ifs
    · exact Set.indicator_of_notMem (fun h => hi (w458670 h hμ ▸ hb)) _
    · rfl

private theorem w808114 {g : w566519} {κ m : ℕ} {i₀ kl w202795 : ℕ} (α : w536022 κ m) (j : ℕ) (μ : ℝ) :
    w437361 g i₀ kl w202795 α j μ ≤ 1 := by
  by_cases h : ∃ i, μ ∈ g.w158275 i
  · obtain ⟨i, hi⟩ := h
    rw [w065870 α j hi]
    split_ifs <;> simp
  · push_neg at h
    unfold w437361
    rw [Finset.sum_eq_zero (fun b _ => by split_ifs <;> simp [Set.indicator_of_notMem (h b)])]
    exact zero_le_one

private theorem w288748 {g : w566519} {κ m : ℕ} {i₀ kl w202795 : ℕ} (α : w536022 κ m) :
    w849085 m (w437361 g i₀ kl w202795 α) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => w808114 α j μ⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold w437361
    refine Finset.measurable_sum _ (fun i _ => ?_)
    split_ifs
    · exact measurable_const.indicator measurableSet_Ioc
    · exact measurable_const
  · unfold w437361
    refine Finset.sum_le_sum (fun i _ => ?_)
    by_cases h1 : (i₀ ≤ i ∧ (α.2 : ℕ) + (j + 1) < m) ∨ (i < i₀ ∧ j + 1 < m)
    · have h2 : (i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m) := by omega
      rw [if_pos h1, if_pos h2]
    · rw [if_neg h1]; positivity
  · funext μ
    unfold w437361
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [if_neg (by omega)]

private theorem w715226 {g : w566519} {κ m : ℕ} {i₀ kl w202795 : ℕ} (hK : i₀ + w202795 ≤ g.K) (α : w536022 κ m) :
    g.w616240 (w437361 g i₀ kl w202795 α) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => by rw [w065870 α j hμ, w065870 α j hμ'], fun j μ h => ?_⟩
  unfold w437361
  refine Finset.sum_eq_zero (fun i hi => ?_)
  have w838541 : i < g.K := by
    have := (Finset.mem_Ico.1 hi).2
    omega
  split_ifs
  · exact Set.indicator_of_notMem (h i w838541) _
  · rfl

private theorem w970759 {g : w566519} {κ m : ℕ} {i₀ kl w202795 : ℕ} (w794563 : kl ≤ i₀) (α : w536022 κ m) (j : ℕ) (μ : ℝ)
    (h : w437361 g i₀ kl w202795 α j μ ≠ 0) :
    ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ - kl + (kl + w202795)), μ ∈ g.w158275 i := by
  unfold w437361 at h
  obtain ⟨i, hi, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have heq : i₀ - kl + (kl + w202795) = i₀ + w202795 := by omega
  refine ⟨i, heq ▸ hi, ?_⟩
  split_ifs at w713276
  · by_contra hμ
    exact w713276 (Set.indicator_of_notMem hμ _)
  · exact absurd rfl w713276

private theorem w016815 : Real.exp (1 / 5) ≤ 5 / 4 := by
  have h1 : Real.exp (1 / 5) ^ 5 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 < (5 / 4 : ℝ) ^ 5 := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  by_contra hlt
  push_neg at hlt
  have : (5 / 4 : ℝ) ^ 5 ≤ Real.exp (1 / 5) ^ 5 := pow_le_pow_left₀ (by norm_num) hlt.le 5
  linarith

theorem w816359 {C c c₀ : ℕ} {sc : w816080} {g : w566519} (hE : w579524 c sc g) {ε Θ : ℝ} {r κ m N : ℕ} {ϖ : ℝ≥0}
    {i₀ kl w202795 : ℕ} (hS : w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795) (hC : 10 ≤ C) (hc : c₀ + 2 ≤ c) {q₀ : ℕ}
    (hq₀ : q₀.Prime) (w893509 : 4 / ε ≤ q₀) (w902058 : (q₀ : ℝ) ≤ 10 / ε) (α : w536022 κ m) :
    w920300.w614766.w192698 c₀ sc g q₀ (i₀ - kl) (kl + w202795) m (w437361 g i₀ kl w202795 α) N := by
  obtain ⟨hR, w619423, -, -⟩ := hE
  have hT : 100 ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have hε := hS.ε_pos
  have w638862 := hS.w421817
  have hΘ := hS.w076532
  have hcc : c₀ ≤ c := by omega
  have w155282 : Θ ^ 2 ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Θ := by linarith
    exact (pow_le_pow_right₀ h1 (by omega : 2 ≤ c)).trans hS.w241964
  have w671688 : 10 * Θ ≤ sc.T := by nlinarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ w857782).trans hR.2.2.2.1
  have w474728 : (q₀ : ℝ) ≤ sc.T := by
    have : 10 / ε ≤ 10 * Θ := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hS.w649033 (by norm_num)
    linarith
  have w794563 := hS.w585913
  have w789783 := hS.w242219
  refine ⟨w111917.mono hcc hR, (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hβ w857782) hcc).trans w619423, hq₀,
    w474728, by omega, ?_, hS.w340158.trans hS.r_le_n, w288748 α, w808114 α, w715226 w789783 α,
    w970759 w794563 α, ?_, ?_⟩
  ·
    have hη := g.w890138
    have w799847 := hS.w551512
    have w823810 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by rw [one_le_inv₀ hε]; linarith)
    have w171090 : (kl : ℝ) < Real.log ε⁻¹ / g.η + 1 := by
      rw [hS.w875444]; exact Nat.ceil_lt_add_one (div_nonneg w823810 hη.le)
    have w550424 : (w202795 : ℝ) < Real.log 2 / g.η + 1 := by
      rw [hS.w510850]; exact Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
    have hL : ((kl + w202795 : ℕ) : ℝ) * g.η ≤ Real.log ε⁻¹ + Real.log 2 + 1 / 5 := by
      push_cast
      have e1 : (kl : ℝ) * g.η ≤ Real.log ε⁻¹ + g.η := by
        have := mul_le_mul_of_nonneg_right w171090.le hη.le
        rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
      have e2 : (w202795 : ℝ) * g.η ≤ Real.log 2 + g.η := by
        have := mul_le_mul_of_nonneg_right w550424.le hη.le
        rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
      nlinarith
    calc Real.exp (((kl + w202795 : ℕ) : ℝ) * g.η) ≤ Real.exp (Real.log ε⁻¹ + Real.log 2 + 1 / 5) :=
          Real.exp_le_exp.2 hL
      _ = ε⁻¹ * 2 * Real.exp (1 / 5) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by norm_num)]
      _ ≤ ε⁻¹ * 2 * (5 / 4) := by gcongr; exact w016815
      _ ≤ q₀ * (1 - 1 / sc.T) := by
          have h1 : 1 - 1 / sc.T ≥ 99 / 100 := by
            rw [ge_iff_le, le_sub_comm, div_le_iff₀ (by linarith)]; nlinarith
          have h2 : 4 * ε⁻¹ ≤ q₀ := by rw [← div_eq_mul_inv]; exact w893509
          have h3 : 0 ≤ ε⁻¹ := by positivity
          nlinarith
  ·
    have w094685 : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀.one_lt.le
    have w186227 : (q₀ : ℝ) ≤ C / ε := by
      refine w902058.trans (div_le_div_of_nonneg_right ?_ hε.le)
      exact_mod_cast hC
    have w168624 : (1 : ℝ) ≤ C / ε := w094685.trans w186227
    calc (q₀ : ℝ) ^ m * sc.T ^ c₀ ≤ (C / ε) ^ r * sc.T ^ c := by
          gcongr
          · exact (pow_le_pow_left₀ (by linarith) w186227 m).trans (pow_le_pow_right₀ w168624 hS.w340158)
      _ ≤ N := hS.w265841
  · have := hS.w701021
    nlinarith


theorem w029725 {ι : Type} [Fintype ι] {T e' τ H : ℝ} (y : ι → ℝ) (hT : (10 : ℝ) ^ 12 ≤ T)
    (he'0 : 0 ≤ e') (w681963 : e' ≤ (T ^ 21)⁻¹) (w551961 : 0 ≤ τ) (hτ : τ ≤ (T ^ 84)⁻¹) (hy0 : ∀ i, 0 ≤ y i)
    (hy : ∀ i, y i ≤ (T ^ 100)⁻¹) (hM : (Fintype.card ι : ℝ) ≤ T) (hH : H ≤ T ^ 2) :
    2 * (∑ i, (70 * e' + 20 * w176568 (2 * y i + 2 * τ) (4 * T)) +
      √(2 * ((Fintype.card ι : ℝ) * (T ^ 100)⁻¹) +
        (2 * ∑ i, (70 * e' + 20 * w176568 (2 * y i + 2 * τ) (4 * T))) * √H)) ≤
      T ^ (-((1 / 3 : ℝ) ^ 5)) := by
  have w857782 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have w404670 : (0 : ℝ) < T := lt_of_lt_of_le one_pos w857782
  set u := T⁻¹ with w428303
  have hu0 : 0 < u := inv_pos.2 w404670
  have w070823 : u * T = 1 := inv_mul_cancel₀ w404670.ne'
  have hu1 : u ≤ ((10 : ℝ) ^ 12)⁻¹ := by
    rw [w428303]
    exact inv_anti₀ (by positivity) hT
  have hu : u ≤ 1 / 1000 := by
    refine hu1.trans ?_
    norm_num
  have w462571 : ∀ k : ℕ, (T ^ k)⁻¹ = u ^ k := fun k => by rw [w428303, inv_pow]
  simp only [w462571] at w681963 hτ hy
  have hgoal : u ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := by
    have h1 : T ^ (-1 : ℝ) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) :=
      Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    exact h1
  refine le_trans ?_ hgoal
  have w472331 : ∀ i, w176568 (2 * y i + 2 * τ) (4 * T) ≤ 3 * u ^ 21 := by
    intro i
    have hx0 : 0 ≤ 2 * y i + 2 * τ := by linarith [hy0 i]
    have w526466 : u ^ 100 ≤ u ^ 84 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have hx : 2 * y i + 2 * τ ≤ 4 * u ^ 84 := by linarith [hy i]
    have w740312 : 4 * u ^ 84 ≤ 1 / 2 := by
      have : u ^ 84 ≤ u := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
      linarith
    have hb := w883580.w116633 hx0 (hx.trans w740312)
    have hsq : √(2 * y i + 2 * τ) ≤ 2 * u ^ 42 := by
      rw [Real.sqrt_le_left (by positivity)]
      · nlinarith [hx]
    have w254762 : (2 * y i + 2 * τ) * (4 * T) ≤ u ^ 42 := by
      have h1 : (2 * y i + 2 * τ) * (4 * T) ≤ 4 * u ^ 84 * (4 * T) :=
        mul_le_mul_of_nonneg_right hx (by positivity)
      have h2 : 4 * u ^ 84 * (4 * T) = 16 * u ^ 83 := by
        have : u ^ 84 = u ^ 83 * u := pow_succ u 83
        rw [this]
        calc 4 * (u ^ 83 * u) * (4 * T) = 16 * u ^ 83 * (u * T) := by ring
          _ = 16 * u ^ 83 := by rw [w070823, mul_one]
      have h3 : 16 * u ^ 83 ≤ u ^ 42 := by
        have h5 : u ^ 83 = u ^ 42 * u ^ 41 := by rw [← pow_add]
        have w911673 : u ^ 41 ≤ u := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
        have h7 : 0 ≤ u ^ 42 := by positivity
        rw [h5]
        nlinarith
      linarith
    unfold w176568
    rw [Real.sqrt_le_left (by positivity)]
    · have : (3 * u ^ 21) ^ 2 = 9 * u ^ 42 := by ring
      rw [this]
      have w376869 : 0 ≤ u ^ 42 := by positivity
      linarith
  have w826580 : u ≤ 1 := by linarith
  have w012677 : ∀ i, 0 ≤ w176568 (2 * y i + 2 * τ) (4 * T) := fun i => by unfold w176568; positivity
  set E := ∑ i, (70 * e' + 20 * w176568 (2 * y i + 2 * τ) (4 * T)) with w903910
  have w076856 : 0 ≤ E := Finset.sum_nonneg (fun i _ => by have := w012677 i; positivity)
  have w344452 : (Fintype.card ι : ℝ) * u ≤ 1 := by
    calc (Fintype.card ι : ℝ) * u ≤ T * u := mul_le_mul_of_nonneg_right hM hu0.le
      _ = 1 := by rw [mul_comm]; exact w070823
  have w646646 : (0 : ℝ) ≤ Fintype.card ι := by positivity
  have hE : E ≤ 130 * u ^ 20 := by
    have h1 : E ≤ ∑ _i : ι, 130 * u ^ 21 := Finset.sum_le_sum (fun i _ => by
      have := w472331 i
      linarith)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have h2 : (Fintype.card ι : ℝ) * (130 * u ^ 21) = 130 * u ^ 20 * ((Fintype.card ι : ℝ) * u) := by ring
    have h3 : 0 ≤ 130 * u ^ 20 := by positivity
    nlinarith
  have w944985 : √H ≤ T := by
    rw [Real.sqrt_le_left w404670.le]
    exact hH
  rw [w462571 100]
  have w660186 : 2 * ((Fintype.card ι : ℝ) * u ^ 100) + 2 * E * √H ≤ u ^ 18 := by
    have h1 : E * √H ≤ 130 * u ^ 20 * T := mul_le_mul hE w944985 (Real.sqrt_nonneg _) (by positivity)
    have h2 : 130 * u ^ 20 * T = 130 * u ^ 19 := by
      calc 130 * u ^ 20 * T = 130 * u ^ 19 * (u * T) := by ring
        _ = 130 * u ^ 19 := by rw [w070823, mul_one]
    have h3 : (Fintype.card ι : ℝ) * u ^ 100 ≤ u ^ 99 := by
      have : (Fintype.card ι : ℝ) * u ^ 100 = u ^ 99 * ((Fintype.card ι : ℝ) * u) := by ring
      rw [this]
      have : 0 ≤ u ^ 99 := by positivity
      nlinarith
    have h4 : u ^ 99 ≤ u ^ 19 := pow_le_pow_of_le_one hu0.le w826580 (by norm_num)
    have h5 : u ^ 19 = u ^ 18 * u := pow_succ u 18
    have w911673 : 0 ≤ u ^ 18 := by positivity
    have h7 : u ^ 18 * u ≤ u ^ 18 * (1 / 1000) := mul_le_mul_of_nonneg_left hu w911673
    nlinarith
  have hs : √(2 * ((Fintype.card ι : ℝ) * u ^ 100) + 2 * E * √H) ≤ u ^ 9 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc _ ≤ u ^ 18 := w660186
      _ = (u ^ 9) ^ 2 := by ring
  have w004267 : u ^ 9 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le w826580 (by norm_num)
  have w739633 : u ^ 20 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le w826580 (by norm_num)
  have h2 : u ^ 2 ≤ u * (1 / 1000) := by
    have : u ^ 2 = u * u := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hu hu0.le
  nlinarith

end w920300.w125510
