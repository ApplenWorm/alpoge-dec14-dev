module

public import P.M68843

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w654942

open w883580 w357961 w903466 w920300.w047857 w920300.Filter

def w737688 (g : w566519) (m i₀ kl w202795 : ℕ) : w228079 m := fun i j μ =>
  ∑ i' ∈ Finset.Ico (i₀ - kl) (i₀ + w202795),
    if (i₀ ≤ i' ∧ (i : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m) then (g.w158275 i').indicator 1 μ else 0

theorem w897683 (g : w566519) {κ m : ℕ} (i₀ kl w202795 : ℕ) (α : w536022 κ m) :
    w437361 g i₀ kl w202795 α = w737688 g m i₀ kl w202795 α.2 := rfl

theorem w915471 (g : w566519) {a b : ℕ} {μ : ℝ}
    (hμ : μ ∈ Set.Ioc (g.β * Real.exp (a * g.η)) (g.β * Real.exp (b * g.η))) :
    ∃ i ∈ Finset.Ico a b, μ ∈ g.w158275 i := by
  obtain ⟨h1, h2⟩ := hμ
  have hβ := g.w751549
  have hη := g.w890138
  have hμ0 : 0 < μ := lt_of_le_of_lt (by positivity) h1
  have hq : 0 < μ / g.β := div_pos hμ0 hβ
  set x := Real.log (μ / g.β) / g.η with hx
  have w347252 : x * g.η = Real.log (μ / g.β) := by rw [hx]; field_simp
  have hlo : (a : ℝ) < x := by
    have h3 : Real.exp (a * g.η) < μ / g.β := by
      rw [lt_div_iff₀ hβ]; linarith [mul_comm g.β (Real.exp (a * g.η))]
    have h4 := Real.log_lt_log (Real.exp_pos _) h3
    rw [Real.log_exp, ← w347252] at h4
    exact lt_of_mul_lt_mul_right h4 hη.le
  have hhi : x ≤ b := by
    have h3 : μ / g.β ≤ Real.exp (b * g.η) := by
      rw [div_le_iff₀ hβ]; linarith [mul_comm g.β (Real.exp (b * g.η))]
    have h4 := Real.log_le_log hq h3
    rw [Real.log_exp, ← w347252] at h4
    exact le_of_mul_le_mul_right h4 hη
  have hx0 : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg a) hlo
  have hc1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx0).ne'
  refine ⟨⌈x⌉₊ - 1, ?_, ?_⟩
  · rw [Finset.mem_Ico]
    have ha : a < ⌈x⌉₊ := Nat.lt_ceil.mpr hlo
    have hb : ⌈x⌉₊ ≤ b := Nat.ceil_le.mpr hhi
    omega
  · have hcast : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub hc1, Nat.cast_one]
    have hl : (⌈x⌉₊ : ℝ) - 1 < x := by linarith [Nat.ceil_lt_add_one hx0.le]
    have hu : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    unfold w566519.w158275
    rw [hcast]
    constructor
    · have h4 : ((⌈x⌉₊ : ℝ) - 1) * g.η < Real.log (μ / g.β) := by
        rw [← w347252]; exact mul_lt_mul_of_pos_right hl hη
      have h5 := Real.exp_lt_exp.mpr h4
      rw [Real.exp_log hq, lt_div_iff₀ hβ] at h5
      linarith [mul_comm g.β (Real.exp (((⌈x⌉₊ : ℝ) - 1) * g.η))]
    · have e : (⌈x⌉₊ : ℝ) - 1 + 1 = ⌈x⌉₊ := by ring
      rw [e]
      have h4 : Real.log (μ / g.β) ≤ (⌈x⌉₊ : ℝ) * g.η := by
        rw [← w347252]; exact mul_le_mul_of_nonneg_right hu hη.le
      have h5 := Real.exp_le_exp.mpr h4
      rw [Real.exp_log hq, div_le_iff₀ hβ] at h5
      linarith [mul_comm g.β (Real.exp ((⌈x⌉₊ : ℝ) * g.η))]

theorem w255180 (g : w566519) {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.w158275 i) (h' : μ ∈ g.w158275 i') : i = i' := by
  unfold w566519.w158275 at h h'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨w860464, h2'⟩ := h'
  have hβ := g.w751549
  have hη := g.w890138
  have w456038 : Real.exp (i * g.η) < Real.exp ((i' + 1) * g.η) := by
    have := lt_of_lt_of_le h1 h2'
    exact lt_of_mul_lt_mul_left this hβ.le
  have w475049 : Real.exp (i' * g.η) < Real.exp ((i + 1) * g.η) := by
    have := lt_of_lt_of_le w860464 h2
    exact lt_of_mul_lt_mul_left this hβ.le
  rw [Real.exp_lt_exp] at w456038 w475049
  have l1 : (i : ℝ) < i' + 1 := lt_of_mul_lt_mul_right w456038 hη.le
  have w079641 : (i' : ℝ) < i + 1 := lt_of_mul_lt_mul_right w475049 hη.le
  have m1 : i < i' + 1 := by exact_mod_cast l1
  have w066881 : i' < i + 1 := by exact_mod_cast w079641
  omega

theorem w133983 (g : w566519) {m i₀ kl w202795 i' : ℕ} {i : Fin (m + 1)} {j : ℕ} {μ : ℝ}
    (hi' : i' ∈ Finset.Ico (i₀ - kl) (i₀ + w202795)) (hμ : μ ∈ g.w158275 i')
    (hc : (i₀ ≤ i' ∧ (i : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m)) : 1 ≤ w737688 g m i₀ kl w202795 i j μ := by
  unfold w737688
  have e : (if (i₀ ≤ i' ∧ (i : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m) then (g.w158275 i').indicator 1 μ else 0 : ℝ≥0) = 1 := by
    rw [if_pos hc, Set.indicator_of_mem hμ, Pi.one_apply]
  refine le_of_eq_of_le e.symm ?_
  exact Finset.single_le_sum
    (f := fun i' => if (i₀ ≤ i' ∧ (i : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m) then (g.w158275 i').indicator 1 μ else 0)
    (fun _ _ => zero_le) hi'

theorem w566904 (g : w566519) {m i₀ kl w202795 : ℕ} {i : Fin (m + 1)} {j : ℕ} {μ : ℝ}
    (hμ : μ ∈ Set.Ioc (g.β * Real.exp ((i₀ : ℕ) * g.η)) (g.β * Real.exp (((i₀ + w202795 : ℕ) : ℝ) * g.η)))
    (hij : (i : ℕ) + j < m) : 1 ≤ w737688 g m i₀ kl w202795 i j μ := by
  obtain ⟨i', hi', hμ'⟩ := w915471 g hμ
  rw [Finset.mem_Ico] at hi'
  exact w133983 g (by rw [Finset.mem_Ico]; omega) hμ' (Or.inl ⟨hi'.1, hij⟩)

theorem w754294 (g : w566519) {m i₀ kl w202795 : ℕ} {i : Fin (m + 1)} {j : ℕ} {μ : ℝ}
    (hμ : μ ∈ Set.Ioc (g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η)) (g.β * Real.exp ((i₀ : ℕ) * g.η)))
    (hj : j < m) : 1 ≤ w737688 g m i₀ kl w202795 i j μ := by
  obtain ⟨i', hi', hμ'⟩ := w915471 g hμ
  rw [Finset.mem_Ico] at hi'
  exact w133983 g (by rw [Finset.mem_Ico]; omega) hμ' (Or.inr ⟨hi'.2, hj⟩)

theorem w350009 (g : w566519) (m i₀ kl w202795 : ℕ) (i : Fin (m + 1)) (j : ℕ) (μ : ℝ) :
    w737688 g m i₀ kl w202795 i j μ = 0 ∨ w737688 g m i₀ kl w202795 i j μ = 1 := by
  unfold w737688
  by_cases h : ∃ i' ∈ Finset.Ico (i₀ - kl) (i₀ + w202795), μ ∈ g.w158275 i'
  · obtain ⟨i', hi', hμ⟩ := h
    rw [Finset.sum_eq_single_of_mem i' hi' (fun b _ hb => by
      have hnot : μ ∉ g.w158275 b := fun w611074 => hb (w255180 g w611074 hμ)
      rw [Set.indicator_of_notMem hnot]
      split_ifs <;> rfl)]
    rw [Set.indicator_of_mem hμ, Pi.one_apply]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · push_neg at h
    left
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Set.indicator_of_notMem (h b hb)]
    split_ifs <;> rfl

theorem w814383 (g : w566519) {m n : ℕ} (hmn : m ≤ n) (i₀ kl w202795 : ℕ) : w192414 n (w737688 g m i₀ kl w202795) := by
  intro i
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold w737688
    refine Finset.measurable_sum _ fun i' _ => ?_
    split_ifs
    · exact measurable_one.indicator measurableSet_Ioc
    · exact measurable_const
  · rcases w350009 g m i₀ kl w202795 i j μ with h | h <;> simp [h]
  · unfold w737688
    refine Finset.sum_le_sum fun i' _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    unfold w737688
    refine Finset.sum_eq_zero fun i' _ => ?_
    rw [if_neg (by omega)]

end w920300.Filter.w654942
