module

public import P.M60512

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace w357961.w371586
open w919496 w560912
variable {L : Type*} [w694147 L]

theorem w109970 {x y : w560912 L} {φ : ℝ → ℝ} (hφ : Measurable φ)
    (h : ∀ b, ((∀ s, b ≤ φ s) ∧ y.step b = ⊤) ∨ ((∀ s, φ s < b) ∧ y.step b = ⊥) ∨
      ∃ c, (∀ s, b ≤ φ s ↔ c ≤ s) ∧ y.step b = x.step c) : w663959 x y = x.v008408.map fun s => (s, φ s) := by
  refine w562734 x y fun a b => ?_
  rw [map_measureReal_apply (measurable_id'.prodMk hφ) (measurableSet_Ici.prod measurableSet_Ici)]
  rcases h b with ⟨hs, e⟩ | ⟨hs, e⟩ | ⟨c, hs, e⟩
  · rw [e, inf_top_eq, ← w212221]
    congr 1
    ext s
    simp [hs]
  · rw [e, inf_bot_eq, w694147.val_bot, ← measureReal_empty (μ := x.v008408)]
    congr 1
    ext s
    simp [hs]
  · rw [e, ← x.anti.map_sup, ← w212221]
    congr 1
    ext s
    simp [hs]

def w623496 (A δ s : ℝ) : ℝ := max (-A) (min A (δ * ⌊s / δ⌋))

theorem w826852 (A δ : ℝ) : Measurable (w623496 A δ) := by unfold w623496; fun_prop

theorem w060926 (x : w560912 L) (A : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    w663959 x ((x.v189190 δ 0 hδ).v311397 A) = x.v008408.map fun s => (s, w623496 A δ s) := by
  refine w109970 (w826852 A δ) fun b => ?_
  rw [w664324]
  split_ifs with h₁ h₂
  · exact .inl ⟨fun s => h₁.trans (le_max_left _ _), rfl⟩
  · refine .inr (.inr ⟨_, fun s => ?_, rfl⟩)
    rw [w623496, le_max_iff, or_iff_right h₁, le_min_iff, and_iff_right h₂, zero_add, sub_zero, ← div_le_iff₀' hδ,
      ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ]
  · exact .inr (.inl ⟨fun s => max_lt (not_le.1 h₁) (min_lt_of_left_lt (not_le.1 h₂)), rfl⟩)

theorem w589774 {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (s : ℝ) : |s - w623496 A δ s| ≤ δ + max (|s| - A) 0 := by
  have h₁ : δ * ⌊s / δ⌋ ≤ s := (le_div_iff₀' hδ).1 (Int.floor_le _)
  have h₂ : s < δ * (⌊s / δ⌋ + 1) := (div_lt_iff₀' hδ).1 (Int.lt_floor_add_one _)
  have h₃ := le_max_left (|s| - A) 0
  have h₄ := le_max_right (|s| - A) 0
  have h₅ := le_abs_self s
  have h₆ := neg_le_abs s
  generalize max (|s| - A) 0 = m at *
  rw [w623496, abs_le, max_def, min_def]
  split_ifs <;> constructor <;> linarith

theorem w828932 {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : MemLp (fun s : ℝ => s) 2 μ) :
    Tendsto (fun n : ℕ => ∫ s, (s - w623496 n (1 / (n + 1)) s) ^ 2 ∂μ) atTop (𝓝 0) := by
  have w305471 : ∀ (n : ℕ) s, |s - w623496 n (1 / (n + 1)) s| ≤ 1 / (n + 1) + max (|s| - n) 0 := fun n s =>
    w589774 n.cast_nonneg Nat.one_div_pos_of_nat s
  have habs : MemLp (fun s : ℝ => |s|) 2 μ := hμ.abs
  have bound : MemLp (fun s : ℝ => 1 + |s|) 2 μ := (memLp_const (1 : ℝ)).add habs
  have w766448 : ∀ n : ℕ, Measurable fun s => (s - w623496 n (1 / (n + 1)) s) ^ 2 := fun n =>
    (measurable_id'.fun_sub (w826852 n (1 / (n + 1)))).pow_const 2
  have dom : ∀ (n : ℕ) s, ‖(s - w623496 n (1 / (n + 1)) s) ^ 2‖ ≤ (1 + |s|) ^ 2 := fun n s => by
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((w305471 n s).trans (add_le_add ?_ ?_)) 2
    · exact div_le_one_of_le₀ (le_add_of_nonneg_left n.cast_nonneg) (by positivity)
    · exact max_le (sub_le_self _ n.cast_nonneg) (abs_nonneg s)
  have point : ∀ s, Tendsto (fun n : ℕ => s - w623496 n (1 / (n + 1)) s) atTop (𝓝 0) := fun s => by
    refine squeeze_zero_norm' (a := fun n : ℕ => 1 / ((n : ℝ) + 1)) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |s|] with n hn
    have := w305471 n s
    rwa [max_eq_right (sub_nonpos.2 hn), add_zero] at this
  have lim := tendsto_integral_of_dominated_convergence _ (fun n => (w766448 n).aestronglyMeasurable)
    bound.integrable_sq (fun n => .of_forall (dom n)) (.of_forall fun s => (point s).pow 2)
  simpa using lim

theorem w023095 (x : w560912 L) (A : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    w823143 x ((x.v189190 δ 0 hδ).v311397 A) ^ 2 = ∫ s, (s - w623496 A δ s) ^ 2 ∂x.v008408 := by
  rw [w616879, w060926, integral_map (measurable_id'.prodMk (w826852 _ _)).aemeasurable
    (by fun_prop)]

theorem w318948 (x : w560912 L) {δ : ℝ} (hδ : 0 < δ) (A : ℝ≥0) :
    (range ((x.v189190 δ 0 hδ).v311397 A).step).Finite := by
  refine (((finite_Icc ⌈(-A - 0) / δ⌉ ⌈(A - 0) / δ⌉).image fun k : ℤ => x.step (0 + δ * k)).insert ⊥
    |>.insert ⊤).subset ?_
  rintro _ ⟨a, rfl⟩
  rw [w664324]
  split_ifs with h₁ h₂
  · simp
  · refine .inr (.inr ⟨⌈(a - 0) / δ⌉, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, rfl⟩) <;> gcongr
    exact (not_le.1 h₁).le
  · simp

theorem w095859 (x : w560912 L) {ε : ℝ} (hε : 0 < ε) : ∃ y : w560912 L, (range y.step).Finite ∧
    (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧ w823143 x y < ε := by
  obtain ⟨n, hn⟩ := ((w828932 (w292617 x)).eventually_lt_const (pow_pos hε 2)).exists
  rw [← NNReal.coe_natCast n, ← w023095 x n (by positivity)] at hn
  refine ⟨_, w318948 x _ n, fun a => ?_, lt_of_pow_lt_pow_left₀ 2 hε.le hn⟩
  rw [w664324]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]

end w357961.w371586
