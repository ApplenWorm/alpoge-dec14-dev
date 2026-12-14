module
public import P.M46463
public import P.M15119

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w160984

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w171384 (E : w541013 L) (a₀ : ℝ) (j : ℕ) : Set ℝ :=
  Set.Ico (Real.log (a₀ / (E.w368455 j * Real.exp E.w348346))) (Real.log (a₀ / E.w368455 j))

def w564063 (E : w541013 L) (a₀ : ℝ) (j : ℕ) : Set ℝ :=
  Set.Ico (Real.log (a₀ / E.w368455 j) - (E.N₁ : ℝ) * E.g.η) (Real.log (a₀ / (E.w368455 j * Real.exp E.w348346)))

open Classical in
def w659930 (E : w541013 L) (a₀ : ℝ) (s : Finset ℝ) : Finset ℕ :=
  (Finset.range E.w646443).filter fun j => ∃ v ∈ s,
    Real.log (a₀ / (E.w368455 j * Real.exp E.w348346)) ≤ v ∧ v ≤ Real.log (a₀ / E.w368455 j)

theorem w172064 (E : w541013 L) {a₀ : ℝ} (ha : 0 < a₀) (s : Finset ℝ) : (w659930 E a₀ s).card ≤ s.card := by
  classical
  refine Finset.card_le_card_of_injOn (fun j => if hj : ∃ v ∈ s,
      Real.log (a₀ / (E.w368455 j * Real.exp E.w348346)) ≤ v ∧ v ≤ Real.log (a₀ / E.w368455 j) then hj.choose else 0)
    ?_ ?_
  · intro j hj
    have hj' := (Finset.mem_filter.1 hj).2
    simp only [dif_pos hj']
    exact hj'.choose_spec.1
  · intro j hj j' hj' he
    have h1 := (Finset.mem_filter.1 hj).2
    have h2 := (Finset.mem_filter.1 hj').2
    simp only [dif_pos h1, dif_pos h2] at he
    have s1 := h1.choose_spec.2
    have s2 := h2.choose_spec.2
    rw [he] at s1
    exact w716291.w518565 E ha s1.1 s1.2 s2.1 s2.2

theorem w914678 {F : ℝ → ℝ} {l M : ℝ} (hl : 0 ≤ l) (hF : Measurable F)
    (hM : ∀ u ∈ Set.Ioc 0 l, |F u| ≤ M) : IntervalIntegrable F MeasureTheory.volume 0 l := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hl]
  refine MeasureTheory.Measure.integrableOn_of_bounded (M := M) measure_Ioc_lt_top.ne hF.aestronglyMeasurable ?_
  exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2
    (Filter.Eventually.of_forall fun u hu => by rw [Real.norm_eq_abs]; exact hM u hu)

theorem w479975 {ι : Type} (t : Finset ι) (A : ι → Set ℝ) (hA : ∀ i, MeasurableSet (A i))
    (c : ι → ℝ) {l : ℝ} (hl : 0 ≤ l) :
    IntervalIntegrable (fun u => ∑ i ∈ t, (A i).indicator (fun _ => c i) u) MeasureTheory.volume 0 l := by
  refine w914678 (M := ∑ i ∈ t, |c i|) hl
    (Finset.measurable_sum t fun i _ => measurable_const.indicator (hA i)) fun u _ => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases hu : u ∈ A i <;> simp [Set.indicator_apply, hu]

theorem w007153 {a b c l : ℝ} (hl : 0 ≤ l) (hab : a ≤ b) (hc : 0 ≤ c) :
    ∫ u in (0 : ℝ)..l, (Set.Ico a b).indicator (fun _ => c) u ≤ c * (b - a) := by
  rw [intervalIntegral.integral_of_le hl, MeasureTheory.integral_indicator measurableSet_Ico,
    MeasureTheory.setIntegral_const]
  have hmeas : (MeasureTheory.volume.restrict (Set.Ioc 0 l)) (Set.Ico a b) ≤ ENNReal.ofReal (b - a) := by
    rw [MeasureTheory.Measure.restrict_apply measurableSet_Ico]
    exact (MeasureTheory.measure_mono Set.inter_subset_left).trans Real.volume_Ico.le
  have h1 := ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 hab) hmeas
  calc _ = ((MeasureTheory.volume.restrict (Set.Ioc 0 l)) (Set.Ico a b)).toReal * c := rfl
    _ ≤ (b - a) * c := mul_le_mul_of_nonneg_right h1 hc
    _ = c * (b - a) := mul_comm _ _

theorem w007179 {ι : Type} (t : Finset ι) (a b c : ι → ℝ) (hab : ∀ i, a i ≤ b i)
    (hc : ∀ i, 0 ≤ c i) {l : ℝ} (hl : 0 ≤ l) :
    ∫ u in (0 : ℝ)..l, ∑ i ∈ t, (Set.Ico (a i) (b i)).indicator (fun _ => c i) u ≤ ∑ i ∈ t, c i * (b i - a i) := by
  rw [intervalIntegral.integral_finset_sum fun i _ => w914678 (M := |c i|) hl
    (measurable_const.indicator measurableSet_Ico) fun u _ => by
      by_cases hu : u ∈ Set.Ico (a i) (b i) <;> simp [Set.indicator_apply, hu]]
  exact Finset.sum_le_sum fun i _ => w007153 hl (hab i) (hc i)

set_option maxHeartbeats 400000 in
theorem w168543 {E : w541013 L} {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    (h : E.w727536 a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) {r : ℝ} (hnr : (n : ℝ) ≤ r) {s : Finset ℝ}
    (hs : ∀ k u u', (∀ v ∈ s, v < min u u' ∨ max u u' < v) → S k τ u = S k τ u') {u : ℝ} (hu : 0 ≤ u) :
    a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) ≤
      ∑ j ∈ Finset.range E.w646443, (w171384 E a₀ j).indicator (fun _ => E.w368455 j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u +
        ∑ j ∈ w659930 E a₀ s, (w171384 E a₀ j).indicator (fun _ => r * n * a₀) u +
        ∑ j ∈ Finset.range E.w646443, (w564063 E a₀ j).indicator (fun _ => r * n * a₀) u +
        r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η)) := by
  classical
  have ha := h.w643409
  have w029106 : 0 ≤ S k τ u := h.nonneg k τ u
  have w044520 : S k τ u ≤ n :=
    le_trans (Finset.single_le_sum (fun k' _ => h.nonneg k' τ u) (Finset.mem_univ k)) (h.sum_le τ u)
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr0 : 0 ≤ r := w143865.trans hnr
  have w018247 : 0 ≤ r * S k τ u - S k τ u ^ 2 / 2 := by
    have : S k τ u / 2 ≤ r := by linarith
    linarith [mul_nonneg w029106 (sub_nonneg.2 this)]
  have w487160 : r * S k τ u - S k τ u ^ 2 / 2 ≤ r * n := by
    linarith [mul_le_mul_of_nonneg_left w044520 hr0, sq_nonneg (S k τ u)]
  have he0 : 0 < Real.exp (-u) := Real.exp_pos _
  have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hN : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.w477225
  have hη := E.g.w890138
  have hβ := E.g.w751549
  have w605702 : 0 < (E.N₁ : ℝ) * E.g.η := mul_pos (by linarith) hη
  have w403606 : 0 ≤ r * n * a₀ := by positivity
  have w800715 : ∀ j, 0 < E.w368455 j := fun j => mul_pos hβ (Real.exp_pos _)
  have hψ : ∀ j, 0 ≤ E.w368455 j *
      (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) := by
    intro j
    have hF : (E.flat a₀ (S k) τ j : ℝ) ≤ n := by exact_mod_cast w541013.w231238 h k τ j
    have hF0 : (0 : ℝ) ≤ E.flat a₀ (S k) τ j := Nat.cast_nonneg _
    refine mul_nonneg (w800715 j).le ?_
    linarith [mul_nonneg hF0 (show (0 : ℝ) ≤ r - ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2 by linarith)]
  have T1 : 0 ≤ ∑ j ∈ Finset.range E.w646443, (w171384 E a₀ j).indicator (fun _ => E.w368455 j *
      (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u :=
    Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => hψ j) _
  have w074002 : 0 ≤ ∑ j ∈ w659930 E a₀ s, (w171384 E a₀ j).indicator (fun _ => r * n * a₀) u :=
    Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => w403606) _
  have w561525 : 0 ≤ ∑ j ∈ Finset.range E.w646443, (w564063 E a₀ j).indicator (fun _ => r * n * a₀) u :=
    Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => w403606) _
  have w276988 : 0 ≤ r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η)) := by positivity
  have hL : a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) ≤ r * n * a₀ :=
    calc a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) ≤ a₀ * ((r * n) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul w487160 he1 he0.le (by positivity)) ha.le
      _ = r * n * a₀ := by ring
  by_cases h0 : S k τ u = 0
  · have : a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) = 0 := by rw [h0]; ring
    linarith
  obtain ⟨w484200, w671607⟩ := h.supp k τ u h0
  have hμ0 : 0 < a₀ * Real.exp (-u) := mul_pos ha he0
  have w373281 : a₀ * Real.exp (-u) ≤ a₀ := mul_le_of_le_one_right ha.le he1
  have w196687 : Real.log (a₀ / (a₀ * Real.exp (-u))) = u := by
    rw [show a₀ / (a₀ * Real.exp (-u)) = Real.exp u by rw [Real.exp_neg]; field_simp, Real.log_exp]
  have hhi : ∀ j, Real.log (a₀ / E.w368455 j) = Real.log a₀ - Real.log E.g.β - j * E.N₁ * E.g.η :=
    w716291.w124137 E ha
  have hlo : ∀ j, Real.log (a₀ / (E.w368455 j * Real.exp E.w348346)) =
      Real.log a₀ - Real.log E.g.β - j * E.N₁ * E.g.η - E.w348346 := w716291.w519549 E ha
  have w496657 : Real.log (a₀ * Real.exp (-u)) = Real.log a₀ - u := by
    rw [Real.log_mul ha.ne' he0.ne', Real.log_exp]; ring
  have h1 : Real.log E.g.β < Real.log a₀ - u := w496657 ▸ Real.log_lt_log hβ w484200
  have h3 : a₀ * Real.exp (-u) ≤ E.w368455 E.w646443 := w671607.trans (w716291.w849238 E (Nat.sub_le _ _))
  have h5 : Real.log (E.w368455 E.w646443) = Real.log E.g.β + E.w646443 * E.N₁ * E.g.η := by
    unfold w541013.w368455
    rw [Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp]
  have h4 : Real.log a₀ - u ≤ Real.log E.g.β + E.w646443 * E.N₁ * E.g.η := w496657 ▸ h5 ▸ Real.log_le_log hμ0 h3
  have w846707 : 0 < (Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η) := div_pos (by linarith) w605702
  have w858620 : (Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η) ≤ E.w646443 := by
    rw [div_le_iff₀ w605702]; linarith
  have hc1 : 1 ≤ ⌈(Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η)⌉₊ :=
    Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 w846707).ne'
  obtain ⟨j, hj⟩ : ∃ j, j = ⌈(Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η)⌉₊ - 1 := ⟨_, rfl⟩
  have w268762 : (j : ℝ) < (Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η) := by
    have := Nat.ceil_lt_add_one w846707.le
    rw [hj, Nat.cast_sub hc1]; push_cast; linarith
  have w271128 : (Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η) ≤ (j : ℝ) + 1 := by
    rw [hj, Nat.cast_sub hc1]; push_cast; linarith [Nat.le_ceil ((Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η))]
  have w706711 : j < E.w646443 := by
    have : ⌈(Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η)⌉₊ ≤ E.w646443 := Nat.ceil_le.2 w858620
    omega
  have hu1 : u < Real.log (a₀ / E.w368455 j) := by
    have := (lt_div_iff₀ w605702).1 w268762
    rw [hhi]; linarith
  have hu2 : Real.log (a₀ / E.w368455 j) - (E.N₁ : ℝ) * E.g.η ≤ u := by
    have := (div_le_iff₀ w605702).1 w271128
    rw [hhi]; linarith
  by_cases hlj : Real.log (a₀ / (E.w368455 j * Real.exp E.w348346)) ≤ u
  · have hPc : u ∈ w171384 E a₀ j := ⟨hlj, hu1⟩
    have w635673 := w800715 j
    have w905320 : E.w368455 j < a₀ * Real.exp (-u) := by
      have w911673 := (Real.lt_log_iff_exp_lt (div_pos ha w635673)).1 hu1
      rw [lt_div_iff₀ w635673] at w911673
      rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos u)]
      linarith
    have w073399 : a₀ * Real.exp (-u) ≤ E.w368455 j * Real.exp E.w348346 := by
      have w911673 := (Real.log_le_iff_le_exp (div_pos ha (by positivity))).1 hlj
      rw [div_le_iff₀ (by positivity)] at w911673
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)]
      linarith
    have w025119 : a₀ * Real.exp (-u) ∈ E.w317654 j := by
      rw [w716291.w845413 E j]
      exact ⟨w905320, w073399⟩
    by_cases hb : j ∈ w659930 E a₀ s
    · have h7 : r * n * a₀ ≤ ∑ j ∈ w659930 E a₀ s, (w171384 E a₀ j).indicator (fun _ => r * n * a₀) u := by
        have := Finset.single_le_sum (f := fun j' => (w171384 E a₀ j').indicator (fun _ => r * n * a₀) u)
          (fun j' _ => Set.indicator_nonneg (fun _ _ => w403606) _) hb
        rwa [Set.indicator_of_mem hPc] at this
      linarith
    · have w573381 : ∀ v ∈ s, v < Real.log (a₀ / (E.w368455 j * Real.exp E.w348346)) ∨ Real.log (a₀ / E.w368455 j) < v := by
        intro v hvs
        by_contra hc
        push_neg at hc
        exact hb (Finset.mem_filter.2 ⟨Finset.mem_range.2 w706711, v, hvs, hc.1, hc.2⟩)
      have hconst := w716291.w355212 E ha (hs k) w573381 w025119
      have hF : (E.flat a₀ (S k) τ j : ℝ) = S k τ (Real.log (a₀ / (a₀ * Real.exp (-u)))) :=
        w716291.w914451 (fun τ' u' => h.nat k τ' u') w025119 hconst
      rw [w196687] at hF
      have hlen0 : 0 ≤ E.w348346 := by unfold w541013.w348346; exact mul_nonneg (by linarith) hη.le
      have w317313 : E.w348346 ≤ (E.N₁ : ℝ) * E.g.η := by unfold w541013.w348346; linarith
      have w328243 : a₀ * Real.exp (-u) - E.w368455 j ≤ a₀ * ((E.N₁ : ℝ) * E.g.η) := by
        have hq : 0 < a₀ * Real.exp (-u) / E.w368455 j := div_pos hμ0 w635673
        have g1 := Real.one_sub_inv_le_log_of_pos hq
        have g2 : Real.log (a₀ * Real.exp (-u) / E.w368455 j) ≤ E.w348346 := by
          rw [Real.log_le_iff_le_exp hq, div_le_iff₀ w635673]
          linarith
        rw [inv_div] at g1
        have w731638 : a₀ * Real.exp (-u) - E.w368455 j = a₀ * Real.exp (-u) * (1 - E.w368455 j / (a₀ * Real.exp (-u))) := by
          field_simp
        rw [w731638]
        calc a₀ * Real.exp (-u) * (1 - E.w368455 j / (a₀ * Real.exp (-u))) ≤ a₀ * Real.exp (-u) * E.w348346 :=
              mul_le_mul_of_nonneg_left (by linarith) hμ0.le
          _ ≤ a₀ * ((E.N₁ : ℝ) * E.g.η) := mul_le_mul w373281 w317313 hlen0 ha.le
      have w376869 : E.w368455 j * (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) *
          ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) ≤ ∑ j ∈ Finset.range E.w646443, (w171384 E a₀ j).indicator (fun _ =>
          E.w368455 j * (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) *
            ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u := by
        have := Finset.single_le_sum (f := fun j' => (w171384 E a₀ j').indicator (fun _ => E.w368455 j' *
          (r * (E.flat a₀ (S k) τ j' : ℝ) - (E.flat a₀ (S k) τ j' : ℝ) * ((E.flat a₀ (S k) τ j' : ℝ) - 1) / 2)) u)
          (fun j' _ => Set.indicator_nonneg (fun _ _ => hψ j') _) (Finset.mem_range.2 w706711)
        rwa [Set.indicator_of_mem hPc] at this
      rw [hF] at w376869
      have w004267 : a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) =
          E.w368455 j * (r * S k τ u - S k τ u ^ 2 / 2) +
            (a₀ * Real.exp (-u) - E.w368455 j) * (r * S k τ u - S k τ u ^ 2 / 2) := by ring
      have w754179 : (a₀ * Real.exp (-u) - E.w368455 j) * (r * S k τ u - S k τ u ^ 2 / 2) ≤
          a₀ * ((E.N₁ : ℝ) * E.g.η) * (r * n) := mul_le_mul w328243 w487160 w018247 (by positivity)
      have w206190 : E.w368455 j * (r * S k τ u - S k τ u ^ 2 / 2) ≤
          E.w368455 j * (r * S k τ u - S k τ u * (S k τ u - 1) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) w635673.le
      have h12 : a₀ * ((E.N₁ : ℝ) * E.g.η) * (r * n) ≤ r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η)) := by
        have : 0 ≤ r * n * a₀ * ((E.N₁ : ℝ) * E.g.η) := by positivity
        linarith
      linarith
  · have hG : u ∈ w564063 E a₀ j := by
      simp only [w564063, Set.mem_Ico]
      exact ⟨hu2, not_le.1 hlj⟩
    have h7 : r * n * a₀ ≤ ∑ j ∈ Finset.range E.w646443, (w564063 E a₀ j).indicator (fun _ => r * n * a₀) u := by
      have := Finset.single_le_sum (f := fun j' => (w564063 E a₀ j').indicator (fun _ => r * n * a₀) u)
        (fun j' _ => Set.indicator_nonneg (fun _ _ => w403606) _) (Finset.mem_range.2 w706711)
      rwa [Set.indicator_of_mem hG] at this
    linarith

theorem w460749 {E : w541013 L} {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    (h : E.w727536 a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) {r l : ℝ} (hnr : (n : ℝ) ≤ r) (hl : 0 ≤ l)
    (hmeas : Measurable (S k τ)) :
    a₀ * ∫ u in (0 : ℝ)..l, (r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u) ≤
      ∑ j ∈ Finset.range E.w646443, E.w348346 * E.w368455 j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) +
        r * n * a₀ * (2 * (E.N₁ * E.g.η) * l + J * E.w348346 + E.w646443 * E.g.η) := by
  classical
  obtain ⟨s, w340300, hs⟩ := h.w162415 τ
  have ha := h.w643409
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr0 : 0 ≤ r := w143865.trans hnr
  have w403606 : 0 ≤ r * n * a₀ := by positivity
  have hN : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.w477225
  have hη := E.g.w890138
  have hlen0 : 0 ≤ E.w348346 := by unfold w541013.w348346; exact mul_nonneg (by linarith) hη.le
  have hB : ((w659930 E a₀ s).card : ℝ) ≤ J := by exact_mod_cast (w172064 E ha s).trans w340300
  have hlo : ∀ j, Real.log (a₀ / (E.w368455 j * Real.exp E.w348346)) = Real.log (a₀ / E.w368455 j) - E.w348346 := by
    intro j
    rw [w716291.w519549 E ha, w716291.w124137 E ha]
  have hψ : ∀ j, 0 ≤ E.w368455 j *
      (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) := by
    intro j
    have hF : (E.flat a₀ (S k) τ j : ℝ) ≤ n := by exact_mod_cast w541013.w231238 h k τ j
    have hF0 : (0 : ℝ) ≤ E.flat a₀ (S k) τ j := Nat.cast_nonneg _
    refine mul_nonneg (mul_pos E.g.w751549 (Real.exp_pos _)).le ?_
    linarith [mul_nonneg hF0 (show (0 : ℝ) ≤ r - ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2 by linarith)]
  have hint : IntervalIntegrable (fun u => a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)))
      MeasureTheory.volume 0 l := by
    refine w914678 (M := a₀ * (r * n)) hl (by fun_prop) fun u hu => ?_
    have w029106 : 0 ≤ S k τ u := h.nonneg k τ u
    have w044520 : S k τ u ≤ n :=
      le_trans (Finset.single_le_sum (fun k' _ => h.nonneg k' τ u) (Finset.mem_univ k)) (h.sum_le τ u)
    have w018247 : 0 ≤ r * S k τ u - S k τ u ^ 2 / 2 := by
      have : S k τ u / 2 ≤ r := by linarith
      linarith [mul_nonneg w029106 (sub_nonneg.2 this)]
    have w487160 : r * S k τ u - S k τ u ^ 2 / 2 ≤ r * n := by
      linarith [mul_le_mul_of_nonneg_left w044520 hr0, sq_nonneg (S k τ u)]
    have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hu.1])
    rw [abs_of_nonneg (by positivity)]
    calc a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) ≤ a₀ * ((r * n) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul w487160 he1 (Real.exp_pos _).le (by positivity)) ha.le
      _ = a₀ * (r * n) := by ring
  have w674330 := w479975 (Finset.range E.w646443) (w171384 E a₀) (fun _ => measurableSet_Ico)
    (fun j => E.w368455 j * (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) *
      ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) hl
  have w399631 := w479975 (w659930 E a₀ s) (w171384 E a₀) (fun _ => measurableSet_Ico)
    (fun _ => r * n * a₀) hl
  have w514551 := w479975 (Finset.range E.w646443) (w564063 E a₀) (fun _ => measurableSet_Ico)
    (fun _ => r * n * a₀) hl
  have w532452 : IntervalIntegrable (fun _ : ℝ => r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η))) MeasureTheory.volume 0 l :=
    intervalIntegrable_const
  have w756327 : IntervalIntegrable (fun u =>
      ∑ j ∈ Finset.range E.w646443, (w171384 E a₀ j).indicator (fun _ => E.w368455 j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u +
        ∑ j ∈ w659930 E a₀ s, (w171384 E a₀ j).indicator (fun _ => r * n * a₀) u) MeasureTheory.volume 0 l := w674330.add w399631
  have w240142 : IntervalIntegrable (fun u =>
      ∑ j ∈ Finset.range E.w646443, (w171384 E a₀ j).indicator (fun _ => E.w368455 j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u +
        ∑ j ∈ w659930 E a₀ s, (w171384 E a₀ j).indicator (fun _ => r * n * a₀) u +
        ∑ j ∈ Finset.range E.w646443, (w564063 E a₀ j).indicator (fun _ => r * n * a₀) u) MeasureTheory.volume 0 l :=
    w756327.add w514551
  have w370989 : IntervalIntegrable (fun u =>
      ∑ j ∈ Finset.range E.w646443, (w171384 E a₀ j).indicator (fun _ => E.w368455 j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u +
        ∑ j ∈ w659930 E a₀ s, (w171384 E a₀ j).indicator (fun _ => r * n * a₀) u +
        ∑ j ∈ Finset.range E.w646443, (w564063 E a₀ j).indicator (fun _ => r * n * a₀) u +
        r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η))) MeasureTheory.volume 0 l := w240142.add w532452
  have w585370 : ∫ u in (0 : ℝ)..l, ∑ j ∈ Finset.range E.w646443, (w171384 E a₀ j).indicator (fun _ => E.w368455 j *
               (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u ≤
      ∑ j ∈ Finset.range E.w646443, E.w348346 * E.w368455 j * (r * (E.flat a₀ (S k) τ j : ℝ) -
        (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) := by
    refine (w007179 (Finset.range E.w646443) (fun j => Real.log (a₀ / (E.w368455 j * Real.exp E.w348346)))
      (fun j => Real.log (a₀ / E.w368455 j)) (fun j => E.w368455 j * (r * (E.flat a₀ (S k) τ j : ℝ) -
        (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2))
      (fun j => by simp only [hlo]; linarith) hψ hl).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hlo]
    ring
  have w153466 : ∫ u in (0 : ℝ)..l, ∑ j ∈ w659930 E a₀ s, (w171384 E a₀ j).indicator (fun _ => r * n * a₀) u ≤
      J * (r * n * a₀ * E.w348346) := by
    refine (w007179 (w659930 E a₀ s) (fun j => Real.log (a₀ / (E.w368455 j * Real.exp E.w348346)))
      (fun j => Real.log (a₀ / E.w368455 j)) (fun _ => r * n * a₀) (fun j => by simp only [hlo]; linarith)
      (fun _ => w403606) hl).trans ?_
    rw [Finset.sum_congr rfl fun j _ => show r * n * a₀ * (Real.log (a₀ / E.w368455 j) -
      Real.log (a₀ / (E.w368455 j * Real.exp E.w348346))) = r * n * a₀ * E.w348346 by rw [hlo]; ring,
      Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hB (by positivity)
  have w710860 : ∫ u in (0 : ℝ)..l, ∑ j ∈ Finset.range E.w646443, (w564063 E a₀ j).indicator (fun _ => r * n * a₀) u ≤
      E.w646443 * (r * n * a₀ * E.g.η) := by
    refine (w007179 (Finset.range E.w646443) (fun j => Real.log (a₀ / E.w368455 j) - (E.N₁ : ℝ) * E.g.η)
      (fun j => Real.log (a₀ / (E.w368455 j * Real.exp E.w348346))) (fun _ => r * n * a₀)
      (fun j => by simp only [hlo]; unfold w541013.w348346; linarith) (fun _ => w403606) hl).trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl fun j _ => show r * n * a₀ * (Real.log (a₀ / (E.w368455 j * Real.exp E.w348346)) -
      (Real.log (a₀ / E.w368455 j) - (E.N₁ : ℝ) * E.g.η)) = r * n * a₀ * E.g.η by
        rw [hlo]; unfold w541013.w348346; ring,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmono := intervalIntegral.integral_mono_on hl hint w370989 fun u hu => w168543 h k τ hnr hs hu.1
  rw [intervalIntegral.integral_add w240142 w532452, intervalIntegral.integral_add w756327 w514551,
    intervalIntegral.integral_add w674330 w399631, intervalIntegral.integral_const] at hmono
  rw [← intervalIntegral.integral_const_mul]
  simp only [smul_eq_mul, sub_zero] at hmono
  linarith [hmono, w585370, w153466, w710860]

end w920300.w160984

end
