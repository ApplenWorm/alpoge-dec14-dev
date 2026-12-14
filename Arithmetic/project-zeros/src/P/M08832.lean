module

public import P.M39422
public import P.M48968
public import P.M05336
public import P.M30272
public import P.M57483
public import P.M11420
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

namespace w920300.w124839

open MeasureTheory

theorem w989240 {η β a Δ : ℝ} (hη : 0 < η) (w333829 : η ≤ β) (w291315 : 4 * β ≤ Δ)
    (hΔ : Δ ≤ 1) (ha : 0 ≤ a) {ψ : ℕ → ℝ} (w774950 : ∀ k, 0 ≤ ψ k)
    (w936800 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) :
    Measurable (w596893 η β a Δ ψ) ∧
      (∀ u, 0 ≤ w596893 η β a Δ ψ u ∧ w596893 η β a Δ ψ u ≤ w901869 η β ψ) ∧
      (∀ u, u ∉ Set.Ico a (a + Δ) → w596893 η β a Δ ψ u = 0) ∧
      (∀ u, a + β ≤ u → u ≤ a + Δ - β - η →
        (1 - β) * w901869 η β ψ ≤ w596893 η β a Δ ψ u) ∧
      eVariationOn (w596893 η β a Δ ψ) Set.univ ≤ ENNReal.ofReal (4 * w901869 η β ψ) ∧
      w901869 η β ψ * Δ / 8 ≤ ∫ u in a..a + Δ, w596893 η β a Δ ψ u ∧
      ∫ u in a..a + Δ, |w596893 η β a Δ ψ u - (∫ v in a..a + Δ, w596893 η β a Δ ψ v) / Δ| ≤
        64 * β / Δ * ∫ v in a..a + Δ, w596893 η β a Δ ψ v ∧
      ∑ s ∈ w341811 η β a Δ, Real.exp ((s : ℝ) * η / 2) ≤ Δ / η * Real.exp ((a + Δ) / 2) := by
  obtain ⟨hm, hb, hsupp⟩ := w058878.w821186 hη w333829 w291315 hΔ ha w774950 w936800
  have w800715 : ∀ u, a + β ≤ u → u ≤ a + Δ - β - η →
      (1 - β) * w901869 η β ψ ≤ w596893 η β a Δ ψ u := fun u h1 h2 =>
    w058878.w575027 hη w333829 w291315 hΔ ha w774950 w936800 u h1 h2
  obtain ⟨m1, w066881⟩ := w058878.w263975 hη w333829 w291315 hΔ hm (fun u => (hb u).1)
    (fun u => (hb u).2) w800715
  exact ⟨hm, hb, hsupp, w800715, w058878.w764383 hη w333829 w291315 hΔ ha w774950 w936800, m1, w066881,
    w058878.w241661 hη w333829 w291315 ha⟩

theorem w253712 {f g : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    (hg : Integrable g) (h0 : ∀ u, 0 ≤ f u) (hfg : ∀ u, f u ≤ g u) (T : ℝ) :
    ∫ u in (0 : ℝ)..T, f u ≤ ∫ u, g u := by
  have hfi : Integrable f := hg.mono' hf (Filter.Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 u)]; exact hfg u)
  rcases le_or_gt 0 T with hT | hT
  · rw [intervalIntegral.integral_of_le hT]
    calc ∫ u in Set.Ioc 0 T, f u ≤ ∫ u in Set.Ioc 0 T, g u :=
          setIntegral_mono hfi.integrableOn hg.integrableOn hfg
      _ ≤ ∫ u, g u := setIntegral_le_integral hg
          (Filter.Eventually.of_forall fun u => (h0 u).trans (hfg u))
  · rw [intervalIntegral.integral_of_ge hT.le]
    have := setIntegral_nonneg (μ := volume) (s := Set.Ioc T 0) measurableSet_Ioc
      (fun u _ => h0 u)
    have := integral_nonneg (μ := volume) fun u => (h0 u).trans (hfg u)
    linarith

theorem w408660 {η β : ℝ} (hη : 0 < η) {ψ : ℕ → ℝ} (w774950 : ∀ k, 0 ≤ ψ k)
    (w936800 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) (s : ℕ) (u : ℝ) :
    w697876 η ψ s u ≤ ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1),
      (Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k) u := by
  have hG : 0 ≤ ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1),
      (Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k) u :=
    Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => w774950 k) _
  unfold w697876
  split_ifs with hu
  · set j := ⌊(u - (s : ℝ) * η) / η⌋₊ with hj
    by_cases w241779 : ψ j = 0
    · rw [w241779]; exact hG
    have w896197 : ((j : ℝ) + 1) * η ≤ β := not_lt.1 fun h => w241779 (w936800 j h)
    have hq : 0 ≤ (u - (s : ℝ) * η) / η := div_nonneg (by linarith) hη.le
    have w525050 : j ∈ Finset.range (⌊β / η⌋₊ + 1) := by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.le_floor
      rw [le_div_iff₀ hη]; nlinarith
    have hmem : u ∈ Set.Ico (((s : ℝ) + j) * η) (((s : ℝ) + j + 1) * η) := by
      have h1 : (j : ℝ) ≤ (u - (s : ℝ) * η) / η := Nat.floor_le hq
      have h2 : (u - (s : ℝ) * η) / η < j + 1 := Nat.lt_floor_add_one _
      rw [le_div_iff₀ hη] at h1; rw [div_lt_iff₀ hη] at h2
      constructor <;> nlinarith
    calc ψ j = (Set.Ico (((s : ℝ) + j) * η) (((s : ℝ) + j + 1) * η)).indicator (fun _ => ψ j) u :=
          (Set.indicator_of_mem hmem (fun _ => ψ j)).symm
      _ ≤ _ := Finset.single_le_sum (f := fun k : ℕ =>
          (Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k) u)
          (fun k _ => Set.indicator_nonneg (fun _ _ => w774950 k) _) w525050
  · exact hG

theorem w193393 {η β a Δ : ℝ} (hη : 0 < η) (ha : 0 ≤ a) {ψ : ℕ → ℝ}
    (w774950 : ∀ k, 0 ≤ ψ k) (w936800 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) {s : ℕ}
    (hs : s ∈ w341811 η β a Δ) {T : ℝ} (hT : a + Δ ≤ T) :
    (∀ u, w697876 η ψ s u ≠ 0 → (s : ℝ) * η ≤ u ∧ u < (s : ℝ) * η + β) ∧
      (∀ u, 0 ≤ w697876 η ψ s u) ∧
      ∫ u in (0 : ℝ)..T, w697876 η ψ s u ≤ η * w901869 η β ψ ∧
      ∫ u in (0 : ℝ)..T, w697876 η ψ s u * Real.exp (-u) ≤
        Real.exp (-((s : ℝ) * η)) * (η * w901869 η β ψ) := by
  have hsupp : ∀ u, w697876 η ψ s u ≠ 0 → (s : ℝ) * η ≤ u ∧ u < (s : ℝ) * η + β := by
    intro u hu
    unfold w697876 at hu
    split_ifs at hu with h
    · refine ⟨h, ?_⟩
      have w896197 : ((⌊(u - (s : ℝ) * η) / η⌋₊ : ℝ) + 1) * η ≤ β :=
        not_lt.1 fun h' => hu (w936800 _ h')
      have h2 : (u - (s : ℝ) * η) / η < ⌊(u - (s : ℝ) * η) / η⌋₊ + 1 := Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hη] at h2
      linarith
    · exact absurd rfl hu
  have hnn : ∀ u, 0 ≤ w697876 η ψ s u := fun u => by
    unfold w697876
    split_ifs
    · exact w774950 _
    · exact le_rfl
  have w672386 : Measurable (w697876 η ψ s) := by
    show Measurable fun u => if (s : ℝ) * η ≤ u then ψ ⌊(u - s * η) / η⌋₊ else 0
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      ((measurable_from_nat (f := ψ)).comp
        (Measurable.comp (Nat.measurable_floor (R := ℝ))
          ((measurable_id.sub_const _).div_const _))) measurable_const
  let G : ℝ → ℝ := fun u => ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1),
    (Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k) u
  have w654377 : ∀ k : ℕ, Integrable
      ((Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k)) :=
    fun k => (integrableOn_const (by simp [Real.volume_Ico])).integrable_indicator
      measurableSet_Ico
  have w498175 : Integrable G := integrable_finsetSum _ fun k _ => w654377 k
  have w330732 : ∫ u, G u = η * w901869 η β ψ := by
    rw [integral_finsetSum _ fun k _ => w654377 k]
    simp only [integral_indicator_const _ measurableSet_Ico, smul_eq_mul]
    unfold w901869
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.volume_real_Ico_of_le (by nlinarith)]
    ring
  have hle := w408660 hη w774950 w936800 s
  refine ⟨hsupp, hnn, ?_, ?_⟩
  · rw [← w330732]
    exact w253712 w672386.aestronglyMeasurable w498175 hnn hle T
  · rw [← w330732, ← integral_const_mul]
    refine w253712 (f := fun u => w697876 η ψ s u * Real.exp (-u))
      (w672386.mul (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable
      (w498175.const_mul _) (fun u => mul_nonneg (hnn u) (Real.exp_pos _).le) (fun u => ?_) T
    show w697876 η ψ s u * Real.exp (-u) ≤ Real.exp (-((s : ℝ) * η)) * G u
    by_cases hc : w697876 η ψ s u = 0
    · rw [hc, zero_mul]
      exact mul_nonneg (Real.exp_pos _).le
        (Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => w774950 k) _)
    calc w697876 η ψ s u * Real.exp (-u) ≤ w697876 η ψ s u * Real.exp (-((s : ℝ) * η)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(hsupp u hc).1])) (hnn u)
      _ = Real.exp (-((s : ℝ) * η)) * w697876 η ψ s u := mul_comm _ _
      _ ≤ Real.exp (-((s : ℝ) * η)) * G u :=
          mul_le_mul_of_nonneg_left (hle u) (Real.exp_pos _).le

end w920300.w124839
