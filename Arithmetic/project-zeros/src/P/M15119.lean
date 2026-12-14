module

public import P.M32793

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators NNReal

namespace w920300.w716291

open w541013

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w741107 (a₀ : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ≥0 := fun d μ =>
  if 0 < μ ∧ (d : ℝ) < f (Real.log (a₀ / μ)) then 1 else 0

def w375367 (E : w541013 L) (a₀ : ℝ) (f : (L ≃ₐ[ℚ] L) → ℝ → ℝ) : w541013.w263970 L := fun τ j =>
  ⌊sInf ((fun μ => f τ (Real.log (a₀ / μ))) '' E.w317654 j)⌋₊

section Local

variable (E : w541013 L)

theorem w416854 (j : ℕ) : E.w368455 j * Real.exp E.w348346 ∈ E.w317654 j := by
  have hN := E.w477225
  have h2 : 2 ≤ (j + 1) * E.N₁ := le_trans hN (Nat.le_mul_of_pos_left _ (Nat.succ_pos j))
  have hmem : (j + 1) * E.N₁ - 2 ∈ E.v205952 j := by
    rw [v205952, Finset.mem_Ico, add_mul, one_mul]
    rw [add_mul, one_mul] at h2
    generalize j * E.N₁ = a at *
    omega
  refine Set.mem_iUnion₂.2 ⟨_, hmem, ?_⟩
  have ht : (((j + 1) * E.N₁ - 2 : ℕ) : ℝ) = (j : ℝ) * E.N₁ + E.N₁ - 2 := by
    rw [Nat.cast_sub h2]; push_cast; ring
  have htop : E.w368455 j * Real.exp E.w348346 =
      E.g.β * Real.exp (((j : ℝ) * E.N₁ + E.N₁ - 2 + 1) * E.g.η) := by
    simp only [w368455, w348346]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  show _ ∈ Set.Ioc _ _
  rw [htop, ht, Set.mem_Ioc]
  refine ⟨mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) E.g.w751549, le_rfl⟩
  nlinarith [E.g.w890138]

theorem w519549 {a₀ : ℝ} (ha : 0 < a₀) (j : ℕ) :
    Real.log (a₀ / (E.w368455 j * Real.exp E.w348346)) =
      Real.log a₀ - Real.log E.g.β - j * E.N₁ * E.g.η - E.w348346 := by
  have hβ := E.g.w751549
  have h1 : 0 < E.g.β * Real.exp (j * E.N₁ * E.g.η) := mul_pos hβ (Real.exp_pos _)
  simp only [w368455]
  rw [Real.log_div ha.ne' (mul_pos h1 (Real.exp_pos _)).ne', Real.log_mul h1.ne' (Real.exp_pos _).ne',
    Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  ring

theorem w312882 {j : ℕ} {μ : ℝ} (hμ : μ ∈ E.w317654 j) :
    E.w368455 j < μ ∧ μ ≤ E.w368455 j * Real.exp E.w348346 := by
  obtain ⟨t, ht, hμt⟩ := Set.mem_iUnion₂.1 hμ
  rw [v205952, Finset.mem_Ico] at ht
  have h2n : t + 2 ≤ (j + 1) * E.N₁ := by
    have := ht.2
    generalize (j + 1) * E.N₁ = a at this ⊢
    omega
  have h1 : ((j * E.N₁ : ℕ) : ℝ) ≤ t := by exact_mod_cast ht.1
  have h2 : ((t + 2 : ℕ) : ℝ) ≤ ((j + 1) * E.N₁ : ℕ) := by exact_mod_cast h2n
  push_cast at h1 h2
  have hl : E.g.β * Real.exp (t * E.g.η) < μ := hμt.1
  have hr : μ ≤ E.g.β * Real.exp ((t + 1) * E.g.η) := hμt.2
  have hη := E.g.w890138
  have hβ := E.g.w751549
  constructor
  · refine lt_of_le_of_lt ?_ hl
    simp only [w368455]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hβ.le
  · refine hr.trans ?_
    simp only [w368455, w348346]
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hβ.le

theorem w332672 {a₀ : ℝ} (ha : 0 < a₀) {j : ℕ} {μ : ℝ} (hμ : μ ∈ E.w317654 j) :
    Real.log (a₀ / (E.w368455 j * Real.exp E.w348346)) ≤ Real.log (a₀ / μ) ∧
      Real.log (a₀ / μ) ≤ Real.log (a₀ / E.w368455 j) := by
  obtain ⟨h1, h2⟩ := w716291.w312882 E hμ
  have hl : 0 < E.w368455 j := mul_pos E.g.w751549 (Real.exp_pos _)
  have hμ0 : 0 < μ := hl.trans h1
  exact ⟨Real.log_le_log (div_pos ha (hμ0.trans_le h2)) (div_le_div_of_nonneg_left ha.le hμ0 h2),
    Real.log_le_log (div_pos ha hμ0) (div_le_div_of_nonneg_left ha.le hl h1.le)⟩


theorem w845413 (j : ℕ) : E.w317654 j = Set.Ioc (E.w368455 j) (E.w368455 j * Real.exp E.w348346) := by
  have hf : Monotone fun t : ℕ => E.g.β * Real.exp (t * E.g.η) := fun a b hab =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hab)
      E.g.w890138.le)) E.g.w751549.le
  have key := hf.biUnion_Ico_Ioc_map_succ (j * E.N₁) ((j + 1) * E.N₁ - 1)
  have e1 : E.w317654 j = ⋃ i ∈ Set.Ico (j * E.N₁) ((j + 1) * E.N₁ - 1),
      Set.Ioc ((fun t : ℕ => E.g.β * Real.exp (t * E.g.η)) i)
        ((fun t : ℕ => E.g.β * Real.exp (t * E.g.η)) (Order.succ i)) := by
    ext μ
    simp [w317654, v205952, w883580.w566519.w158275, Order.succ_eq_add_one]
  have h1 : 1 ≤ (j + 1) * E.N₁ :=
    le_trans (by norm_num) (le_trans E.w477225 (Nat.le_mul_of_pos_left _ (Nat.succ_pos j)))
  have c2 : (((j + 1) * E.N₁ - 1 : ℕ) : ℝ) = (j : ℝ) * E.N₁ + E.N₁ - 1 := by
    rw [Nat.cast_sub h1]; push_cast; ring
  rw [e1, key]
  simp only [w368455, w348346, c2, Nat.cast_mul]
  congr 1
  rw [mul_assoc E.g.β, ← Real.exp_add]
  congr 2
  ring

theorem w122375 (j : ℕ) : MeasurableSet (E.w317654 j) := by
  rw [w845413]; exact measurableSet_Ioc

theorem w849238 {i j : ℕ} (h : i ≤ j) : E.w368455 i ≤ E.w368455 j :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (Nat.cast_nonneg _)) E.g.w890138.le)) E.g.w751549.le

theorem w152019 {j j' : ℕ} {μ : ℝ} (h1 : μ ∈ E.w317654 j) (h2 : μ ∈ E.w317654 j') : j = j' := by
  rw [w845413] at h1 h2
  have hη := E.g.w890138
  have hβ := E.g.w751549
  have hN : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have key : ∀ i i', i < i' → E.w368455 i * Real.exp E.w348346 < E.w368455 i' := by
    intro i i' hii
    have : ((i : ℝ) + 1) ≤ i' := by exact_mod_cast hii
    simp only [w368455, w348346]
    rw [mul_assoc E.g.β, ← Real.exp_add]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) hβ
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 this) hN) hη.le]
  rcases lt_trichotomy j j' with h | h | h
  · exact absurd (h2.1.trans_le h1.2) (not_lt.2 (key j j' h).le)
  · exact h
  · exact absurd (h1.1.trans_le h2.2) (not_lt.2 (key j' j h).le)

theorem w242014 {j : ℕ} (hj : j < E.w646443) : E.w317654 j ⊆ Set.Ioc E.g.β (E.w368455 E.w646443) := by
  rw [w845413]
  intro μ hμ
  have hη := E.g.w890138
  have hβ := E.g.w751549
  have hN : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have w706711 : (j : ℝ) + 1 ≤ E.w646443 := by exact_mod_cast hj
  constructor
  · refine lt_of_le_of_lt ?_ hμ.1
    simp only [w368455]
    exact le_mul_of_one_le_right hβ.le
      (Real.one_le_exp (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hN) hη.le))
  · refine hμ.2.trans ?_
    simp only [w368455, w348346]
    rw [mul_assoc E.g.β, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 w706711) hN) hη.le]

theorem w124137 {a₀ : ℝ} (ha : 0 < a₀) (j : ℕ) :
    Real.log (a₀ / E.w368455 j) = Real.log a₀ - Real.log E.g.β - j * E.N₁ * E.g.η := by
  simp only [w368455]
  rw [Real.log_div ha.ne' (mul_pos E.g.w751549 (Real.exp_pos _)).ne',
    Real.log_mul E.g.w751549.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem w518565 {a₀ : ℝ} (ha : 0 < a₀) {j j' : ℕ} {v : ℝ}
    (h1 : Real.log (a₀ / (E.w368455 j * Real.exp E.w348346)) ≤ v) (h2 : v ≤ Real.log (a₀ / E.w368455 j))
    (w860464 : Real.log (a₀ / (E.w368455 j' * Real.exp E.w348346)) ≤ v) (h2' : v ≤ Real.log (a₀ / E.w368455 j')) :
    j = j' := by
  rw [w716291.w519549 E ha] at h1 w860464
  rw [w716291.w124137 E ha] at h2 h2'
  have hη := E.g.w890138
  have hN : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have hL : E.w348346 = ((E.N₁ : ℝ) - 1) * E.g.η := rfl
  rcases lt_trichotomy j j' with h | h | h
  · exfalso
    have : (j : ℝ) + 1 ≤ j' := by exact_mod_cast h
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 this) hN) hη.le]
  · exact h
  · exfalso
    have : (j' : ℝ) + 1 ≤ j := by exact_mod_cast h
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 this) hN) hη.le]

theorem w355212 {a₀ : ℝ} (ha : 0 < a₀) {s : Finset ℝ} {f : ℝ → ℝ}
    (hf : ∀ u u', (∀ v ∈ s, v < min u u' ∨ max u u' < v) → f u = f u') {j : ℕ}
    (w573381 : ∀ v ∈ s, v < Real.log (a₀ / (E.w368455 j * Real.exp E.w348346)) ∨ Real.log (a₀ / E.w368455 j) < v)
    {μ : ℝ} (hμ : μ ∈ E.w317654 j) :
    ∀ μ' ∈ E.w317654 j, f (Real.log (a₀ / μ')) = f (Real.log (a₀ / μ)) := by
  intro μ' hμ'
  have w971503 := w716291.w332672 E ha hμ
  have w643057 := w716291.w332672 E ha hμ'
  apply hf
  intro v hvs
  rcases w573381 v hvs with h1 | h1
  · exact Or.inl (lt_min (by linarith [w643057.1]) (by linarith [w971503.1]))
  · exact Or.inr (max_lt (by linarith [w643057.2]) (by linarith [w971503.2]))

theorem w584247 (f : w263970 L) (τ : L ≃ₐ[ℚ] L) (d : ℕ) {j₀ : ℕ} (w095346 : j₀ < E.w646443) {μ : ℝ}
    (hμ : μ ∈ E.w317654 j₀) : (E.v500975 f τ d μ : ℝ) = if d < f τ j₀ then 1 else 0 := by
  unfold v500975
  rw [Finset.sum_eq_single j₀]
  · by_cases hd : d < f τ j₀ <;> simp [hd, Set.indicator_apply, hμ]
  · intro j _ w713276
    have : μ ∉ E.w317654 j := fun h' => w713276 (w716291.w152019 E h' hμ)
    by_cases hd : d < f τ j <;> simp [hd, Set.indicator_apply, this]
  · intro h'
    exact absurd (Finset.mem_range.2 w095346) h'

theorem w157849 (f : w263970 L) (τ : L ≃ₐ[ℚ] L) (d : ℕ) {μ : ℝ}
    (hμ : ∀ j < E.w646443, μ ∉ E.w317654 j) : (E.v500975 f τ d μ : ℝ) = 0 := by
  unfold v500975
  rw [Finset.sum_eq_zero fun j hj => by
    by_cases hd : d < f τ j <;> simp [hd, Set.indicator_apply, hμ j (Finset.mem_range.1 hj)]]
  simp

theorem w016050 (m M : ℕ) :
    ∑ d ∈ Finset.range m, (if (d : ℝ) < M then (1 : ℝ) else 0) ≤ M := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Finset.range m).filter (fun d : ℕ => (d : ℝ) < M) ⊆ Finset.range M := by
    intro d hd
    exact Finset.mem_range.2 (by exact_mod_cast (Finset.mem_filter.1 hd).2)
  exact_mod_cast (Finset.card_le_card this).trans (Finset.card_range M).le

theorem w527436 {β X : ℝ} (hβ : 0 < β) {φ ψ : ℝ → ℝ}
    (hφ : AEStronglyMeasurable φ (volume.restrict (Set.Ioi 0)))
    (hψ : AEStronglyMeasurable ψ (volume.restrict (Set.Ioi 0)))
    (hφ1 : ∀ μ, |φ μ| ≤ 1) (w368949 : ∀ μ, |ψ μ| ≤ 1) (hs : ∀ μ, φ μ ≠ 0 → β < μ ∧ μ ≤ X) :
    IntegrableOn (fun μ => φ μ * ψ μ / μ) (Set.Ioi 0) := by
  have hm : AEStronglyMeasurable (fun μ => φ μ * ψ μ / μ) (volume.restrict (Set.Ioi 0)) :=
    ((hφ.aemeasurable.mul hψ.aemeasurable).div aemeasurable_id).aestronglyMeasurable
  have hG : Integrable ((Set.Ioc β X).indicator fun _ => 1 / β) (volume.restrict (Set.Ioi 0)) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (lt_of_le_of_lt (Measure.restrict_apply_le _ _) measure_Ioc_lt_top).ne
  refine Integrable.mono' hG hm (ae_restrict_of_forall_mem measurableSet_Ioi fun μ (hμ : 0 < μ) => ?_)
  by_cases hz : φ μ = 0
  · rw [hz, zero_mul, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => (one_div_pos.2 hβ).le) _
  · obtain ⟨hl, hr⟩ := hs μ hz
    rw [Set.indicator_of_mem (Set.mem_Ioc.2 ⟨hl, hr⟩), Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hμ]
    calc |φ μ| * |ψ μ| / μ ≤ 1 / μ :=
          div_le_div_of_nonneg_right (by nlinarith [hφ1 μ, w368949 μ, abs_nonneg (φ μ), abs_nonneg (ψ μ)]) hμ.le
      _ ≤ 1 / β := one_div_le_one_div_of_le hβ hl.le

theorem w598924 {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ μ in Set.Ioi 0, (Set.Ioc a b).indicator (1 : ℝ → ℝ) μ * 1 / μ = Real.log (b / a) := by
  have e : (fun μ : ℝ => (Set.Ioc a b).indicator (1 : ℝ → ℝ) μ * 1 / μ) =
      (Set.Ioc a b).indicator (fun μ => μ⁻¹) := by
    ext μ
    by_cases hμ : μ ∈ Set.Ioc a b
    · rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ, Pi.one_apply, one_mul, one_div]
    · rw [Set.indicator_apply, if_neg hμ, Set.indicator_apply, if_neg hμ, zero_mul, zero_div]
  have hsub : Set.Ioc a b ⊆ Set.Ioi 0 := by
    intro x hx
    exact ha.trans hx.1
  rw [e, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 hsub,
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]

theorem w393675 {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun μ => (Set.Ioc a b).indicator (1 : ℝ → ℝ) μ * 1 / μ) (Set.Ioi 0) :=
  w527436 (X := b) ha (measurable_one.indicator measurableSet_Ioc).aestronglyMeasurable
    aestronglyMeasurable_const
    (fun μ => by by_cases hμ : μ ∈ Set.Ioc a b <;> simp [Set.indicator_apply, hμ])
    (fun μ => by simp)
    (fun μ w713276 => by have := Set.mem_of_indicator_ne_zero w713276; exact this)

theorem w597677 (m : ℕ) (a b : w354910 L)
    (w824370 : ∀ τ d, IntegrableOn (fun μ => (a τ d μ : ℝ) * a τ d μ / μ) (Set.Ioi 0))
    (w917417 : ∀ τ d, IntegrableOn (fun μ => (b τ d μ : ℝ) * b τ d μ / μ) (Set.Ioi 0))
    (hab : ∀ τ d, IntegrableOn (fun μ => (a τ d μ : ℝ) * b τ d μ / μ) (Set.Ioi 0)) :
    w060503 m a b = ∑ τ, ∑ d ∈ Finset.range m, ∫ μ in Set.Ioi 0, ((a τ d μ : ℝ) - b τ d μ) ^ 2 / μ := by
  unfold w060503 w979548 w883580.w081091
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [show (fun μ => ((a τ d μ : ℝ) - b τ d μ) ^ 2 / μ) = fun μ =>
      ((a τ d μ : ℝ) * a τ d μ / μ + (b τ d μ : ℝ) * b τ d μ / μ) - 2 * ((a τ d μ : ℝ) * b τ d μ / μ) from
    funext fun μ => by ring]
  rw [integral_sub, integral_add, integral_const_mul]
  all_goals first
    | exact (w824370 τ d).add (w917417 τ d)
    | exact (hab τ d).const_mul 2
    | exact w824370 τ d
    | exact w917417 τ d

end Local

theorem w648685 {a₀ : ℝ} {f : ℝ → ℝ} {d : ℕ} {μ : ℝ} (hμ : 0 < μ) :
    (w741107 a₀ f d μ : ℝ) = if (d : ℝ) < f (Real.log (a₀ / μ)) then 1 else 0 := by
  unfold w741107
  by_cases hd : (d : ℝ) < f (Real.log (a₀ / μ))
  · rw [if_pos ⟨hμ, hd⟩, if_pos hd, NNReal.coe_one]
  · rw [if_neg (fun h => hd h.2), if_neg hd, NNReal.coe_zero]

theorem w914912 {E : w541013 L} {a₀ : ℝ} {f : (L ≃ₐ[ℚ] L) → ℝ → ℝ} (hf : ∀ τ u, 0 ≤ f τ u) (τ : L ≃ₐ[ℚ] L) {j : ℕ}
    {μ : ℝ} (hμ : μ ∈ E.w317654 j) : (w375367 E a₀ f τ j : ℝ) ≤ f τ (Real.log (a₀ / μ)) := by
  unfold w375367
  have h0 : 0 ≤ sInf ((fun μ => f τ (Real.log (a₀ / μ))) '' E.w317654 j) :=
    Real.sInf_nonneg (by rintro _ ⟨ν, _, rfl⟩; exact hf _ _)
  refine le_trans (Nat.floor_le h0) (csInf_le ⟨0, ?_⟩ ⟨μ, hμ, rfl⟩)
  rintro _ ⟨ν, _, rfl⟩
  exact hf _ _


theorem w914451 {E : w541013 L} {a₀ : ℝ} {f : (L ≃ₐ[ℚ] L) → ℝ → ℝ} (w083233 : ∀ τ u, ∃ m : ℕ, f τ u = m) {τ : L ≃ₐ[ℚ] L}
    {j : ℕ} {μ : ℝ} (hμ : μ ∈ E.w317654 j)
    (hc : ∀ μ' ∈ E.w317654 j, f τ (Real.log (a₀ / μ')) = f τ (Real.log (a₀ / μ))) :
    (w375367 E a₀ f τ j : ℝ) = f τ (Real.log (a₀ / μ)) := by
  have w102701 : (fun μ => f τ (Real.log (a₀ / μ))) '' E.w317654 j = {f τ (Real.log (a₀ / μ))} := by
    ext x
    constructor
    · rintro ⟨μ', hμ', rfl⟩
      exact hc μ' hμ'
    · rintro rfl
      exact ⟨μ, hμ, rfl⟩
  obtain ⟨m, hm⟩ := w083233 τ (Real.log (a₀ / μ))
  unfold w375367
  rw [w102701, csInf_singleton, hm, Nat.floor_natCast]

end w920300.w716291
