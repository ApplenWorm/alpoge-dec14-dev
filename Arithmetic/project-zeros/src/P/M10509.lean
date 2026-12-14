module

public import P.M07107

@[expose] public section

namespace w920300.v850939

open Real MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem w813335 {η β : ℝ} (hη : 0 < η) {ψ : ℕ → ℝ}
    (hψ : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) {s : ℕ} {u : ℝ}
    (h : w697876 η ψ s u ≠ 0) : (s : ℝ) * η ≤ u ∧ u < s * η + β := by
  unfold w697876 at h
  split_ifs at h with h1
  · refine ⟨h1, ?_⟩
    by_contra h2
    push_neg at h2
    apply h
    apply hψ
    have hl := Nat.lt_floor_add_one ((u - s * η) / η)
    have h3 : u - s * η < ((⌊(u - s * η) / η⌋₊ : ℝ) + 1) * η := by
      rwa [div_lt_iff₀ hη] at hl
    linarith
  · exact absurd rfl h

theorem w904759 (sh : G → ℕ → ℝ) {K0 : ℕ} (T : ℝ) {f g : G → ℝ → ℝ} {A w : ℝ}
    (hw : w ≤ Real.log 2) (hf : ∀ τ u, f τ u ≠ 0 → A ≤ u ∧ u < A + w)
    (hg : ∀ τ u, g τ u ≠ 0 → A ≤ u ∧ u < A + w) : w289877 sh K0 T f g = 0 := by
  unfold w289877
  refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun j hj => ?_
  simp only [Finset.mem_filter] at hp
  simp only [Finset.mem_Icc] at hj
  have w159769 : Real.log 2 ≤ j * Real.log p := by
    have h1 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.1.two_le
    have h2 : Real.log 2 ≤ Real.log p := Real.log_le_log (by positivity) h1
    have h3 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.2.1.one_lt.le)
    have h4 : (1 : ℝ) ≤ j := by exact_mod_cast hj.1
    nlinarith
  have hz : ∀ (c τ : G), ∫ u in (0 : ℝ)..T,
      f τ (u - j * Real.log p) * g (c ^ j * τ) u * rexp (-u) = 0 := by
    intro c τ
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u _ => ?_).trans
      (by simp)
    simp only
    by_cases h1 : f τ (u - j * Real.log p) = 0
    · simp [h1]
    by_cases h2 : g (c ^ j * τ) u = 0
    · simp [h2]
    exfalso
    have h5 := hf τ _ h1
    have w911673 := hg _ u h2
    linarith [h5.1, w911673.2]
  simp [hz]

theorem w712143.w867333 {g : ℝ → ℝ} {c A w : ℝ} (T : ℝ) (hw : 0 ≤ w)
    (hc : ∀ u, |g u| ≤ c) (hs : ∀ u, g u ≠ 0 → A ≤ u ∧ u < A + w) :
    |∫ u in (0 : ℝ)..T, g u| ≤ c * w := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  have hg : g = (Set.Ico A (A + w)).indicator g := by
    funext u
    by_cases h : g u = 0
    · simp [Set.indicator_apply, h]
    · exact (Set.indicator_of_mem (show u ∈ Set.Ico A (A + w) from hs u h) g).symm
  rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc, hg,
    setIntegral_indicator measurableSet_Ico, ← Real.norm_eq_abs]
  have hlt : volume (Set.uIoc (0 : ℝ) T ∩ Set.Ico A (A + w)) < ⊤ :=
    (measure_mono Set.inter_subset_right).trans_lt (by simp)
  refine (norm_setIntegral_le_of_norm_le_const (C := c) hlt fun u _ => by
    rw [Real.norm_eq_abs]
    exact hc u).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hc0
  calc volume.real (Set.uIoc (0 : ℝ) T ∩ Set.Ico A (A + w))
      ≤ volume.real (Set.Ico A (A + w)) := measureReal_mono Set.inter_subset_right
        (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    _ = w := by rw [Real.volume_real_Ico]; simp [hw]

theorem w644493 {f : G → ℝ → ℝ} (hf : w733139 f) {n A w T : ℝ} (hw : 0 ≤ w)
    (hn : ∀ τ u, |f τ u| ≤ n) (w416359 : G) (h0 : ∀ τ, τ ≠ w416359 → ∀ u, f τ u = 0)
    (hs : ∀ u, f w416359 u ≠ 0 → A ≤ u ∧ u < A + w) :
    |w917169 T f| ≤ n * w * rexp (-A) ∧ |v296260 T f| ≤ n * w := by
  have w143865 : 0 ≤ n := (abs_nonneg _).trans (hn w416359 0)
  refine ⟨?_, ?_⟩
  · unfold w917169
    rw [Finset.sum_eq_single w416359 (fun τ _ hτ => by simp [h0 τ hτ])
      (fun h => absurd (Finset.mem_univ _) h)]
    have key := w712143.w867333 (g := fun u => f w416359 u * rexp (-u))
      (c := n * rexp (-A)) T hw (fun u => ?_) (fun u h => hs u (left_ne_zero_of_mul h))
    · exact key.trans_eq (mul_right_comm _ _ _)
    by_cases h : f w416359 u = 0
    · simp only [h, zero_mul, abs_zero]
      exact mul_nonneg w143865 (Real.exp_pos _).le
    · obtain ⟨h1, -⟩ := hs u h
      rw [abs_mul, Real.abs_exp]
      exact mul_le_mul (hn w416359 u) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le w143865
  · unfold v296260
    rw [Finset.sum_eq_single w416359 (fun τ _ hτ => by simp [h0 τ hτ])
      (fun h => absurd (Finset.mem_univ _) h)]
    exact w712143.w867333 T hw (hn w416359) hs

end w920300.v850939
