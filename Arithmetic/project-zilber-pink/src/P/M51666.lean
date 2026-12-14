module
public import P.M35080

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w307353
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type} [Fintype ι] {A C : ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}

omit [Fact p.Prime] in
theorem w939184 (γ : ℕ → ι → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : ∀ i, μ ∉ U i) : w626881 U γ m μ = 0 :=
  Finset.sum_eq_zero fun i _ => by simp [w868153, Set.indicator_of_notMem (hμ i)]

omit [Fact p.Prime] in
theorem w935134 (w563258 : Pairwise (Function.onFun Disjoint U)) (γ : ℕ → ι → ℝ≥0) (m : ℕ) {i : ι} {μ : ℝ}
    (hμ : μ ∈ U i) : w626881 U γ m μ = γ m i * μ.toNNReal := by
  unfold w626881
  rw [Finset.sum_eq_single i]
  · simp [w868153, Set.indicator_of_mem hμ]
  · intro j _ hj
    have : μ ∉ U j := fun h => Set.disjoint_left.1 (w563258 hj) h hμ
    simp [w868153, Set.indicator_of_notMem this]
  · intro h; exact absurd (Finset.mem_univ i) h

omit [Fact p.Prime] in
theorem w989140 {m : ℕ} (hm : m < n) {i : ι} {μ : ℝ} (hμ : μ ∈ U i) (hpos : 0 < μ) :
    w781501 n U A C m i * μ.toNNReal ≤ A m μ - C m μ := by
  unfold w781501
  rw [if_pos hm]
  have h := ciInf_le (OrderBot.bddBelow (Set.range fun μ : U i => (A m μ - C m μ) / (μ : ℝ).toNNReal))
    (⟨μ, hμ⟩ : U i)
  have w713276 : μ.toNNReal ≠ 0 := by simpa using hpos
  calc (⨅ μ : U i, (A m μ - C m μ) / (μ : ℝ).toNNReal) * μ.toNNReal
      ≤ (A m μ - C m μ) / μ.toNNReal * μ.toNNReal := mul_le_mul_of_nonneg_right h zero_le
    _ = A m μ - C m μ := div_mul_cancel₀ _ w713276

omit [Fact p.Prime] in
theorem w923413 (n j : ℕ) : (Finset.range n).filter (j < ·) = Finset.Ico (j + 1) n := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

omit [Fact p.Prime] in
theorem w139874 (w563258 : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ) (m : ℕ) (μ : ℝ) :
    w626881 U (w781501 n U A C) m μ ≤ A m μ - C m μ := by
  by_cases hμ : ∃ i, μ ∈ U i
  · obtain ⟨i, hi⟩ := hμ
    rw [w935134 w563258 _ _ hi]
    by_cases hm : m < n
    · exact w989140 hm hi (hpos i μ hi)
    · simp [w781501, hm]
  · push_neg at hμ
    rw [w939184 _ _ hμ]
    exact zero_le

omit [Fact p.Prime] in
theorem w788938 (w563258 : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ)
    (hUc : (⋃ i, U i) = v383305 p) (hAC : ∀ m, ∀ μ ∈ v383305 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (j : ℕ) (μ : ℝ) :
    ∑ m ∈ (Finset.range n).filter (j < ·), w626881 U (w781501 n U A C) m μ ≤ C j μ := by
  by_cases w743437 : μ ∈ v383305 p
  · rw [w923413]
    induction h : n - j using Nat.strong_induction_on generalizing j with
    | _ k ih =>
      by_cases hj : j + 1 < n
      · rw [Finset.sum_eq_sum_Ico_succ_bot hj]
        have h1 := ih (n - (j + 1)) (by omega) (j + 1) rfl
        have h2 := w139874 (A := A) (C := C) (n := n) w563258 hpos (j + 1) μ
        have h3 := (hAC (j + 1) μ w743437).1
        have h4 := (hAC j μ w743437).2
        calc w626881 U (w781501 n U A C) (j + 1) μ + ∑ m ∈ Finset.Ico (j + 1 + 1) n, w626881 U (w781501 n U A C) m μ
            ≤ (A (j + 1) μ - C (j + 1) μ) + C (j + 1) μ := add_le_add h2 h1
          _ = A (j + 1) μ := tsub_add_cancel_of_le h3
          _ ≤ C j μ := h4
      · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
        exact zero_le
  · have hμ : ∀ i, μ ∉ U i := fun i hi => w743437 (hUc ▸ Set.mem_iUnion.2 ⟨i, hi⟩)
    rw [Finset.sum_eq_zero fun m _ => w939184 _ m hμ]
    exact zero_le

omit [Fact p.Prime] in
theorem w631372 (w563258 : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ)
    (hUc : (⋃ i, U i) = v383305 p) (hAC : ∀ m, ∀ μ ∈ v383305 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (j : ℕ) (μ : ℝ) :
    w098111 n U (w781501 n U A C) (w514563 n U A C) j μ = C j μ :=
  tsub_add_cancel_of_le (w788938 w563258 hpos hUc hAC j μ)

omit [Fact p.Prime] in
theorem w549638 (w262958 : ∀ i, MeasurableSet (U i)) (γ : ℕ → ι → ℝ≥0) (m : ℕ) :
    Measurable (w626881 U γ m) := by
  unfold w626881
  exact Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (Measurable.indicator measurable_real_toNNReal (w262958 i))

omit [Fact p.Prime] in
theorem w191251 (hC : w849085 n C) (w262958 : ∀ i, MeasurableSet (U i))
    (w563258 : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ) (hUc : (⋃ i, U i) = v383305 p)
    (hAC : ∀ m, ∀ μ ∈ v383305 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) : w849085 n (w514563 n U A C) := by
  obtain ⟨w906346, ⟨B, hB⟩, w775492, w543904⟩ := hC
  refine ⟨fun j => (w906346 j).sub (Finset.measurable_sum _ fun m _ => w549638 w262958 _ m),
    ⟨B, fun j μ => tsub_le_self.trans (hB j μ)⟩, fun j μ => ?_, fun j hj => ?_⟩
  · by_cases w743437 : μ ∈ v383305 p
    · by_cases hj : j + 1 < n
      · unfold w514563
        rw [w923413 n j, Finset.sum_eq_sum_Ico_succ_bot hj, ← w923413 n (j + 1)]
        have hS := w788938 (n := n) w563258 hpos hUc hAC (j + 1) μ
        have w291150 := w788938 (n := n) w563258 hpos hUc hAC j μ
        rw [w923413 n j, Finset.sum_eq_sum_Ico_succ_bot hj, ← w923413 n (j + 1)] at w291150
        have h2 := w139874 (A := A) (C := C) (n := n) w563258 hpos (j + 1) μ
        have h3 := (hAC (j + 1) μ w743437).1
        have h4 := (hAC j μ w743437).2
        rw [le_tsub_iff_right w291150, ← add_assoc, add_comm (C (j + 1) μ - _) _, add_assoc,
          tsub_add_cancel_of_le hS]
        calc w626881 U (w781501 n U A C) (j + 1) μ + C (j + 1) μ
            ≤ (A (j + 1) μ - C (j + 1) μ) + C (j + 1) μ := add_le_add h2 le_rfl
          _ = A (j + 1) μ := tsub_add_cancel_of_le h3
          _ ≤ C j μ := h4
      · unfold w514563
        rw [w543904 (j + 1) (by omega)]
        simp
    · have hμ : ∀ i, μ ∉ U i := fun i hi => w743437 (hUc ▸ Set.mem_iUnion.2 ⟨i, hi⟩)
      unfold w514563
      simp only [w939184 _ _ hμ, Finset.sum_const_zero, tsub_zero]
      exact w775492 j μ
  · funext μ
    unfold w514563
    rw [w543904 j hj]
    simp

end w883580.Cone.w307353
