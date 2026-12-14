module

public import P.M66763

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w357961.w080701 w903466 w904492

theorem w114482 (g : w566519) {i i' : ℕ} (h : i ≤ i') :
    g.β * Real.exp (i * g.η) ≤ g.β * Real.exp (i' * g.η) := by
  have : (i : ℝ) * g.η ≤ i' * g.η := mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.w890138.le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) g.w751549.le

theorem w144465 (g : w566519) {i i' : ℕ} (h : i ≠ i') : Disjoint (g.w158275 i) (g.w158275 i') := by
  rw [Set.disjoint_left]
  intro μ hμ hμ'
  simp only [w566519.w158275, Set.mem_Ioc] at hμ hμ'
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · have e := w114482 g (Nat.succ_le_of_lt hlt)
    rw [Nat.cast_succ] at e
    linarith [hμ.2, hμ'.1]
  · have e := w114482 g (Nat.succ_le_of_lt hlt)
    rw [Nat.cast_succ] at e
    linarith [hμ.1, hμ'.2]

theorem w649655 {g : w566519} (s : v088177 g) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.w158275 i) (m : ℕ) :
    s.w321324 m μ = if m < s.f i then s.φ i else 0 := by
  unfold v088177.w321324
  rw [Finset.sum_eq_single i]
  · simp [Set.indicator_apply, hμ]
  · intro i' _ w713276
    have hn : μ ∉ g.w158275 i' := fun h' => Set.disjoint_left.1 (w144465 g w713276) h' hμ
    simp [Set.indicator_apply, hn]
  · intro h
    exact absurd (Finset.mem_range.2 hi) h

theorem w156374 {g : w566519} (s : v088177 g) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.w158275 i) (m : ℕ) :
    s.w321324 m μ = 0 := by
  unfold v088177.w321324
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [Set.indicator_apply, hμ i (Finset.mem_range.1 hi)]

theorem w467919 {g : w566519} (s : v088177 g) (m : ℕ) (μ : ℝ) : s.w321324 m μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.w158275 i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [w649655 s hi hμ]
    split_ifs
    · exact s.w438614 i
    · exact zero_le_one
  · push_neg at h
    rw [w156374 s h]
    exact zero_le_one

theorem w647445 {g : w566519} (s : v088177 g) {n : ℕ} (hf : ∀ i, s.f i ≤ n) : w849085 n s.w321324 := by
  refine ⟨fun m => ?_, ⟨1, w467919 s⟩, fun m μ => ?_, fun m hm => ?_⟩
  · change Measurable fun μ => ∑ i ∈ Finset.range g.K,
      (if m < s.f i then s.φ i * (g.w158275 i).indicator 1 μ else 0)
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases h : m < s.f i
    · simp only [h, if_true]
      exact (measurable_one.indicator (by unfold w566519.w158275; exact measurableSet_Ioc)).const_mul _
    · simp only [h, if_false]
      exact measurable_const
  · unfold v088177.w321324
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega) h2
    · exact zero_le
    · exact le_rfl
  · funext μ
    simp only [v088177.w321324, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hn : ¬ m < s.f i := by have := hf i; omega
    simp [hn]

theorem w521950 {g : w566519} (s : v088177 g) : g.w616240 s.w321324 := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => w156374 s hμ m⟩
  rw [w649655 s hi hμ, w649655 s hi hμ']

theorem w568834 {m a b : ℕ} (h : a ≤ b) :
    (if m < a then (1 : ℝ≥0) else 0) ≤ if m < b then 1 else 0 := by
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 h) h2
  · exact zero_le_one
  · exact le_rfl

theorem w264468 {m a b : ℕ} (h : a ≤ b + 1) :
    (if m + 1 < a then (1 : ℝ≥0) else 0) ≤ if m < b then 1 else 0 := by
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (by omega) h2
  · exact zero_le_one
  · exact le_rfl

theorem w147195 (h : w416668) : w327258 := by
  obtain ⟨c, hc⟩ := w381272 h
  refine ⟨c, ?_⟩
  intro w sc g hR q₀ hq₀ σ₀ σ₁ _ _ _ _ j hcard S hφ hf l L w660186 hout hL N _ w743383 w700772 _ _ _ _ X T₀ T₁ w796717 w882960
    w015004 w340002 _ U hU hU₀ hU₁ hQb hE hN hN' u u' w391890 hu hu' V₀ V₀' w846249 w276190 hp hp' x x' hx hx'
  have hβ := g.w751549
  have hη := g.w890138
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w944431 : (1 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have hK : Real.exp (g.K * g.η) ≤ sc.T := hR.2.2.1
  have w578199 : ∀ i, (S (some (.inr j))).f i ≤ (S none).f i ∧ (S none).f i ≤ (S (some (.inr j))).f i + 1 := by
    intro i
    by_cases hli : l ≤ i ∧ i < l + L
    · rw [w660186 i hli.1 hli.2]; omega
    · rw [hout i (by omega)]; omega
  have hlo : g.β ≤ g.β * Real.exp ((min l g.K : ℕ) * g.η) :=
    le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
  have w475534 : g.β * Real.exp ((min l g.K : ℕ) * g.η) ≤ g.β * Real.exp ((min (l + L) g.K : ℕ) * g.η) :=
    w114482 g (by omega)
  have hhi : g.β * Real.exp ((min (l + L) g.K : ℕ) * g.η) ≤ g.β * sc.T ^ 2 := by
    have e1 := w114482 g (show min (l + L) g.K ≤ g.K by omega)
    have e2 : g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hK hβ.le
    have w694113 : g.β * sc.T ≤ g.β * sc.T ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hβ.le
    linarith
  have w502249 : g.β * Real.exp ((min (l + L) g.K : ℕ) * g.η) / (g.β * Real.exp ((min l g.K : ℕ) * g.η)) ≤
      q₀ * (1 - 1 / sc.T) := by
    rw [mul_div_mul_left _ _ hβ.ne', ← Real.exp_sub, ← sub_mul]
    refine le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hη.le)) hL
    have : ((min (l + L) g.K : ℕ) : ℝ) ≤ (min l g.K : ℕ) + L := by
      exact_mod_cast (show min (l + L) g.K ≤ min l g.K + L by omega)
    linarith
  have w133056 : ∀ m μ, (S (some (.inr j))).w321324 m μ ≤ (S none).w321324 m μ ∧
      (S none).w321324 (m + 1) μ ≤ (S (some (.inr j))).w321324 m μ := by
    intro m μ
    by_cases hμ : ∃ i < g.K, μ ∈ g.w158275 i
    · obtain ⟨i, hi, w494011⟩ := hμ
      have key : ∀ (s : v088177 g) (m : ℕ), s.w321324 m μ = if m < s.f i then s.φ i else 0 :=
        fun s m => w649655 s hi w494011 m
      simp only [key, hφ]
      exact ⟨w568834 (w578199 i).1, w264468 (w578199 i).2⟩
    · push_neg at hμ
      simp only [w156374 _ hμ, le_refl, and_self]
  have hdiff : ∀ m μ, ((S none).w321324 m μ : ℝ) - (S (some (.inr j))).w321324 m μ ≠ 0 →
      (g.β * Real.exp ((min l g.K : ℕ) * g.η) ≤ μ ∧ μ ≤ g.β * Real.exp ((min (l + L) g.K : ℕ) * g.η)) ∧
        g.β / sc.T ^ 2 ≤ g.β * (((S none).w321324 m μ : ℝ) - (S (some (.inr j))).w321324 m μ) ∧
        g.β * (((S none).w321324 m μ : ℝ) - (S (some (.inr j))).w321324 m μ) ≤ μ := by
    intro m μ hd
    by_cases hμ : ∃ i < g.K, μ ∈ g.w158275 i
    · obtain ⟨i, hi, w494011⟩ := hμ
      have key : ∀ (s : v088177 g) (m : ℕ), s.w321324 m μ = if m < s.f i then s.φ i else 0 :=
        fun s m => w649655 s hi w494011 m
      simp only [key, hφ] at hd ⊢
      by_cases hli : l ≤ i ∧ i < l + L
      · have hfi := w660186 i hli.1 hli.2
        rw [hfi] at hd ⊢
        have hm : m = (S (some (.inr j))).f i := by
          by_contra w713276
          rcases Nat.lt_or_gt_of_ne w713276 with h1 | h1
          · simp [h1, show m < (S (some (.inr j))).f i + 1 by omega] at hd
          · simp [show ¬ m < (S (some (.inr j))).f i + 1 by omega, show ¬ m < (S (some (.inr j))).f i by omega] at hd
        subst hm
        rw [if_pos (lt_add_one ((S (some (.inr j))).f i)), if_neg (lt_irrefl ((S (some (.inr j))).f i))]
        simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero, mul_one]
        have hμ1 : g.β * Real.exp (i * g.η) < μ := w494011.1
        have w989617 : μ ≤ g.β * Real.exp ((i + 1) * g.η) := w494011.2
        have e1 := w114482 g (show min l g.K ≤ i by omega)
        have e2 := w114482 g (show i + 1 ≤ min (l + L) g.K by omega)
        rw [Nat.cast_succ] at e2
        have w694113 : g.β ≤ g.β * Real.exp (i * g.η) :=
          le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
        refine ⟨⟨by linarith, by linarith⟩, div_le_self hβ.le w944431, by linarith⟩
      · rw [hout i (by omega)] at hd
        exact absurd (sub_self _) hd
    · push_neg at hμ
      simp only [w156374 _ hμ, NNReal.coe_zero, sub_self, ne_eq, not_true_eq_false] at hd
  exact hc w sc g hR q₀ hq₀ σ₀ σ₁ j hcard (fun α => (S α).w321324) (fun α => w647445 (S α) (hf α))
    (fun α => w521950 (S α)) (fun α => w467919 (S α)) g.β _ _ le_rfl
    (le_mul_of_one_le_right hβ.le w944431) hlo w475534 hhi w502249 w133056 hdiff N w743383 w700772 X T₀ T₁ w796717 w882960 w015004 w340002 U hU
    hU₀ hU₁ hQb hE hN hN' u u' w391890 hu hu' V₀ V₀' w846249 w276190 hp hp' x x' hx hx'

end w883580
