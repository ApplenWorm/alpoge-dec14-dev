module

public import P.M09698
public import P.M54249
public import P.M38826
public import P.M45505
public import P.M04793

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w482768

open w883580 w357961 w357961.w080701 w903466 w920300.Filter

variable {w : w883580.w178017}

theorem w627940 {Γ : Type} [Fintype Γ] (u v : w889322 w Γ) (X X' : w131897 → Γ) (hX : w369767 X) (hX' : w369767 X') :
    w530770 (u.Y X) (v.Y X) = w530770 (u.Y X') (v.Y X') := by
  have h1 := w909958 (u.Y X) (v.Y X)
  have h2 := w909958 (u.Y X') (v.Y X')
  have e1 := v477383.w414997 u X X' hX hX'
  have e2 := v477383.w414997 v X X' hX hX'
  have w694113 : w225675 (u.Y X ⊞₂ v.Y X) = w225675 (u.Y X' ⊞₂ v.Y X') := v477383.w414997 (w889322.w883630 u v) X X' hX hX'
  rw [e1, e2, w694113] at h1
  linarith

theorem w065870 {g : w566519} {κ m : ℕ} (i₀ kl w202795 : ℕ) (α : w536022 κ m) (j i' : ℕ) {μ : ℝ} (hμ : μ ∈ g.w158275 i') :
    w437361 g i₀ kl w202795 α j μ = if i' ∈ Finset.Ico (i₀ - kl) (i₀ + w202795) ∧
      ((i₀ ≤ i' ∧ (α.2 : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m)) then 1 else 0 := by
  unfold w437361
  rw [Finset.sum_congr rfl (g := fun i => if i' = i then
      (if (i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m) then (1 : ℝ≥0) else 0) else 0)]
  · rw [Finset.sum_ite_eq]
    by_cases h1 : i' ∈ Finset.Ico (i₀ - kl) (i₀ + w202795) <;>
      by_cases h2 : (i₀ ≤ i' ∧ (α.2 : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m) <;> simp [h1, h2]
  · intro i _
    by_cases hi : i' = i
    · subst hi
      simp [Set.indicator_of_mem hμ]
    · have hn : μ ∉ g.w158275 i := fun h => Set.disjoint_left.1 (g.w706957 hi) hμ h
      simp [hi, Set.indicator_of_notMem hn]

theorem w808114 {g : w566519} {κ m : ℕ} (i₀ kl w202795 : ℕ) (α : w536022 κ m) (j : ℕ) (μ : ℝ) :
    w437361 g i₀ kl w202795 α j μ ≤ 1 := by
  by_cases hμ : ∃ i', μ ∈ g.w158275 i'
  · obtain ⟨i', h⟩ := hμ
    rw [w065870 i₀ kl w202795 α j i' h]
    split_ifs <;> simp
  · push_neg at hμ
    have h0 : w437361 g i₀ kl w202795 α j μ = 0 := by
      unfold w437361
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs
      · exact Set.indicator_of_notMem (hμ i) _
      · rfl
    rw [h0]
    exact zero_le_one

theorem w572250 {g : w566519} {κ m : ℕ} (i₀ kl w202795 : ℕ) (α : w536022 κ m) {j : ℕ} (hj : m ≤ j) (μ : ℝ) :
    w437361 g i₀ kl w202795 α j μ = 0 := by
  unfold w437361
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [if_neg]
  omega

theorem w172724 {g : w566519} {κ m : ℕ} (i₀ kl w202795 : ℕ) (α : w536022 κ m) (j : ℕ) :
    Measurable (w437361 g i₀ kl w202795 α j) := by
  unfold w437361
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite (MeasurableSet.const _) (measurable_const.indicator measurableSet_Ioc) measurable_const

def w247373 (g : w566519) (i₀ kl w202795 : ℕ) : w566519 where
  β := g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η)
  η := g.η
  K := kl + w202795
  w751549 := mul_pos g.w751549 (Real.exp_pos _)
  w890138 := g.w890138
  w551512 := g.w551512

theorem w256616 (g : w566519) (i₀ kl w202795 i : ℕ) :
    (w247373 g i₀ kl w202795).w158275 i = g.w158275 (i + (i₀ - kl)) := by
  unfold w566519.w158275 w247373
  dsimp only
  congr 1
  · rw [mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring
  · rw [mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring

theorem w299900 {g : w566519} {κ m : ℕ} (i₀ kl w202795 : ℕ) (w794563 : kl ≤ i₀) (α : w536022 κ m) :
    (w247373 g i₀ kl w202795).w616240 (w437361 g i₀ kl w202795 α) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · rw [w256616] at hμ hμ'
    rw [w065870 i₀ kl w202795 α j _ hμ, w065870 i₀ kl w202795 α j _ hμ']
  · unfold w437361
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs
    · refine Set.indicator_of_notMem ?_ _
      have hi' := Finset.mem_Ico.1 hi
      have h := hμ (i - (i₀ - kl)) (by
        show i - (i₀ - kl) < kl + w202795
        omega)
      rwa [w256616, Nat.sub_add_cancel (by omega)] at h
    · rfl

theorem w004407 {g : w566519} {κ m n : ℕ} {i₀ kl w202795 : ℕ} {ε : ℝ} (α : w536022 κ m) (hmn : m ≤ n)
    (w794563 : kl ≤ i₀) (hε : 0 < ε) (w316566 : ε ≤ 1 / 10) (w407437 : w202795 = ⌈Real.log 2 / g.η⌉₊)
    (w171090 : kl = ⌈Real.log ε⁻¹ / g.η⌉₊) :
    w081091 n (w437361 g i₀ kl w202795 α) (w437361 g i₀ kl w202795 α) ≤ m * ε⁻¹ := by
  have w592256 : w081091 n (w437361 g i₀ kl w202795 α) (w437361 g i₀ kl w202795 α) =
      w081091 m (w437361 g i₀ kl w202795 α) (w437361 g i₀ kl w202795 α) := by
    unfold w081091
    symm
    refine Finset.sum_subset (Finset.range_mono hmn) fun j _ hj => ?_
    have hj' : m ≤ j := by simpa using hj
    simp [w572250 i₀ kl w202795 α hj']
  rw [w592256]
  refine (w796912 (w299900 i₀ kl w202795 w794563 α) (w808114 i₀ kl w202795 α)
    (w172724 i₀ kl w202795 α)).trans ?_
  have hη := g.w890138
  have w387727 := g.w551512
  have w513758 : (10 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]
    linarith
  have w308160 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by linarith)
  have w239942 : Real.log ε⁻¹ ≤ ε⁻¹ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have w667311 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have w746835 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc1 : (kl : ℝ) < Real.log ε⁻¹ / g.η + 1 := by
    rw [w171090]
    exact Nat.ceil_lt_add_one (div_nonneg w308160 hη.le)
  have w009678 : (w202795 : ℝ) < Real.log 2 / g.η + 1 := by
    rw [w407437]
    exact Nat.ceil_lt_add_one (div_nonneg w746835 hη.le)
  have hK : ((w247373 g i₀ kl w202795).K : ℝ) * (w247373 g i₀ kl w202795).η ≤ ε⁻¹ := by
    show ((kl + w202795 : ℕ) : ℝ) * g.η ≤ ε⁻¹
    push_cast
    have e1 : Real.log ε⁻¹ / g.η * g.η = Real.log ε⁻¹ := div_mul_cancel₀ _ hη.ne'
    have e2 : Real.log 2 / g.η * g.η = Real.log 2 := div_mul_cancel₀ _ hη.ne'
    nlinarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact mul_le_mul_of_nonneg_left hK hm0

theorem w062719 {sc : w816080} {g : w566519} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ} {ϖ : ℝ≥0} {i₀ kl w202795 : ℕ}
    (hT : w648824.w841544 sc) (hS : w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795) {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] (J : ∀ α : w536022 κ m, w.w514595 sc (Q α.2) (w437361 g i₀ kl w202795 α))
    (B : w131897 → w231710 (κ := κ) Q) (hB : w369767 B) :
    w225675 ((w889322.v361912 fun α => (J α).tow223076.tow889322).Y B) ≤ Θ ^ 4 := by
  classical
  obtain ⟨w017283, -, w251178⟩ := hT
  have w387345 := (w648824.w662499.small sc.T sc.e w017283 w251178).1
  have hBc := (w834876 (E := fun α ω => B ω α)).1 hB
  have w359042 : ∀ α, (J α).Y (fun o => B o α) ∈ w816920 w.A (fun o => B o α) :=
    fun α => ⟨(J α).fix _ (hBc.1 α), (J α).mean _ (hBc.1 α)⟩
  have P : w225675 ((w889322.v361912 fun α => (J α).tow223076.tow889322).Y B) ^ 2 =
      ∑ α, w225675 ((J α).Y fun o => B o α) ^ 2 := by
    rw [← w206583]
    simp only [← w206583]
    exact w648824.w662499.w448256 hBc.2 w359042 w359042
  have hΘ := hS.w076532
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.w340158) hS.r_le
  have hκ := hS.w823281
  have hmn : m ≤ sc.n := hS.w340158.trans hS.r_le_n
  have w038678 : ∀ α : w536022 κ m, w225675 ((J α).Y fun o => B o α) ^ 2 ≤ Θ ^ 2 + 1 := by
    intro α
    have h1 := (abs_le.1 ((J α).w099495 w (hBc.1 α))).2
    have h2 := w004407 (n := sc.n) α hmn hS.w585913 hS.ε_pos hS.w421817 hS.w510850 hS.w875444
    have h3 : (m : ℝ) * ε⁻¹ ≤ Θ ^ 2 := by
      rw [sq]
      exact mul_le_mul hm hS.w649033 (inv_nonneg.2 hS.ε_pos.le) (by linarith)
    linarith
  have hsum : ∑ α : w536022 κ m, w225675 ((J α).Y fun o => B o α) ^ 2 ≤ (κ * (m + 1) : ℝ) * (Θ ^ 2 + 1) := by
    refine (Finset.sum_le_sum fun α _ => w038678 α).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have w428159 : (κ * (m + 1) : ℝ) ≤ Θ * (Θ + 1) :=
    mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have w619423 : Θ * (Θ + 1) * (Θ ^ 2 + 1) ≤ (Θ ^ 4) ^ 2 := by
    have a1 : Θ + 1 ≤ 2 * Θ := by linarith
    have a2 : Θ ^ 2 + 1 ≤ 2 * Θ ^ 2 := by nlinarith
    have a3 : Θ * (Θ + 1) * (Θ ^ 2 + 1) ≤ Θ * (2 * Θ) * (2 * Θ ^ 2) := by
      have w423507 : 0 ≤ Θ := by linarith
      gcongr
    have w531508 : (100 : ℝ) ^ 4 ≤ Θ ^ 4 := pow_le_pow_left₀ (by norm_num) hΘ 4
    have w142267 : 4 * Θ ^ 4 ≤ Θ ^ 4 * Θ ^ 4 := mul_le_mul_of_nonneg_right (by norm_num at w531508; linarith) (by positivity)
    calc Θ * (Θ + 1) * (Θ ^ 2 + 1) ≤ Θ * (2 * Θ) * (2 * Θ ^ 2) := a3
      _ = 4 * Θ ^ 4 := by ring
      _ ≤ Θ ^ 4 * Θ ^ 4 := w142267
      _ = (Θ ^ 4) ^ 2 := by ring
  have hsq : w225675 ((w889322.v361912 fun α => (J α).tow223076.tow889322).Y B) ^ 2 ≤ (Θ ^ 4) ^ 2 := by
    rw [P]
    refine hsum.trans ((mul_le_mul_of_nonneg_right w428159 (by positivity)).trans w619423)
  have h0 := w603083 ((w889322.v361912 fun α => (J α).tow223076.tow889322).Y B)
  have h4 : (0 : ℝ) ≤ Θ ^ 4 := by positivity
  nlinarith

theorem w917368 (sc : w816080) (hT : (10 : ℝ) ^ 5000 ≤ sc.T) : 2 * w648824.v670591 sc 4 ≤ w648824.v670591 sc 5 := by
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have w191841 : (2 : ℝ) ^ (122 : ℕ) ≤ sc.T :=
    le_trans (le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 122)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 122 ≤ 5000))) hT
  have h2 : (2 : ℝ) ≤ sc.T ^ (2 / 243 : ℝ) := by
    have e : ((2 : ℝ) ^ (122 : ℕ)) ^ (2 / 243 : ℝ) = (2 : ℝ) ^ ((122 : ℝ) * (2 / 243)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h3 : (2 : ℝ) ≤ (2 : ℝ) ^ ((122 : ℝ) * (2 / 243)) := by
      have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) (show (1 : ℝ) ≤ 122 * (2 / 243) by norm_num)
      simpa using this
    calc (2 : ℝ) ≤ (2 : ℝ) ^ ((122 : ℝ) * (2 / 243)) := h3
      _ = ((2 : ℝ) ^ (122 : ℕ)) ^ (2 / 243 : ℝ) := e.symm
      _ ≤ sc.T ^ (2 / 243 : ℝ) := Real.rpow_le_rpow (by positivity) w191841 (by norm_num)
  have hsplit : w648824.v670591 sc 5 = w648824.v670591 sc 4 * sc.T ^ (2 / 243 : ℝ) := by
    unfold w648824.v670591
    rw [← Real.rpow_add w404670]
    norm_num
  rw [hsplit]
  have w908112 : 0 ≤ w648824.v670591 sc 4 := by
    unfold w648824.v670591
    positivity
  nlinarith

end w920300.Filter.w482768
