module
public import P.M52190

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961

def w566519.w368565 (g : w566519) (i₀ i₁ : ℕ) : v088177 g where
  φ := fun _ => 1
  f := fun i => if i₀ ≤ i ∧ i < i₁ then 1 else 0
  w438614 := fun _ => le_rfl
  φ_one := fun _ _ => rfl

def v298554.w924992 {g : w566519} {L : ℕ} (t : v298554 g L) (iA : ℕ) : v088177 g where
  φ := fun _ => 1
  f := fun i => if i < iA then t.w721853 i else 0
  w438614 := fun _ => le_rfl
  φ_one := fun _ _ => rfl

theorem w566519.w638674 (g : w566519) {i j : ℕ} (h : i ≠ j) : Disjoint (g.w158275 i) (g.w158275 j) := by
  wlog hij : i < j generalizing i j
  · exact (this (Ne.symm h) (lt_of_le_of_ne (not_lt.mp hij) (Ne.symm h))).symm
  rw [Set.disjoint_left]
  intro x hx hx'
  simp only [w566519.w158275, Set.mem_Ioc] at hx hx'
  have hle : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := by
    apply mul_le_mul_of_nonneg_right _ g.w890138.le
    exact_mod_cast hij
  have : g.β * Real.exp (((i : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((j : ℝ) * g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) g.w751549.le
  linarith [hx.2, hx'.1]

theorem w566519.w991425 (g : w566519) (p : ℕ → Prop) [DecidablePred p] (c : ℕ → ℝ≥0) {i₀ : ℕ}
    (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.w158275 i₀) :
    ∑ i ∈ Finset.range g.K, (if p i then c i * (g.w158275 i).indicator 1 μ else 0) = if p i₀ then c i₀ else 0 := by
  rw [Finset.sum_eq_single i₀]
  · simp [Set.indicator_of_mem hμ]
  · intro b _ hb
    have : μ ∉ g.w158275 b := fun h' => Set.disjoint_left.mp (g.w638674 hb) h' hμ
    simp [Set.indicator_of_notMem this]
  · intro h
    exact absurd (Finset.mem_range.mpr hi₀) h

theorem w566519.w299991 (g : w566519) (p : ℕ → Prop) [DecidablePred p] (c : ℕ → ℝ≥0) {μ : ℝ}
    (hμ : ∀ i < g.K, μ ∉ g.w158275 i) :
    ∑ i ∈ Finset.range g.K, (if p i then c i * (g.w158275 i).indicator 1 μ else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  simp [Set.indicator_of_notMem (hμ i (Finset.mem_range.mp hi))]

theorem w566519.w858808 (g : w566519) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) :
    (g.w368565 i₀ i₁).w321324 = g.w771401 i₀ i₁ := by
  funext m μ
  simp only [v088177.w321324, w566519.w771401, w566519.w368565, one_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [if_true]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨_, h'⟩
      by_contra hc
      rw [if_neg hc] at h'
      exact lt_irrefl 0 h'
    · rintro ⟨h₀, h₁⟩
      exact ⟨lt_of_lt_of_le h₁ h, by rw [if_pos ⟨h₀, h₁⟩]; exact Nat.one_pos⟩
  · rw [if_neg (Nat.pos_iff_ne_zero.mp hm)]
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    split_ifs <;> omega

theorem v298554.w469412 {g : w566519} {L : ℕ} (t : v298554 g L) {iA : ℕ} (h : iA ≤ g.K) :
    (t.w924992 iA).w321324 = t.w114037 iA := by
  funext m μ
  simp only [v088177.w321324, v298554.w114037, v298554.w924992, one_mul]
  rw [← Finset.sum_range_add_sum_Ico _ h]
  have hz : ∑ i ∈ Finset.Ico iA g.K, (if m < (if i < iA then t.w721853 i else 0) then
      (g.w158275 i).indicator (1 : ℝ → ℝ≥0) μ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (Finset.mem_Ico.mp hi).1.not_gt]
    simp
  rw [hz, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [if_pos (Finset.mem_range.mp hi)]

theorem v088177.w744601 {g : w566519} (S : v088177 g) : g.w616240 S.w321324 := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · exact (g.w991425 (fun i => m < S.f i) S.φ hi hμ).trans
      (g.w991425 (fun i => m < S.f i) S.φ hi hμ').symm
  · exact g.w299991 (fun i => m < S.f i) S.φ hμ

theorem v088177.w269961 {g : w566519} (S : v088177 g) (m : ℕ) (μ : ℝ) : S.w321324 m μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.w158275 i
  · obtain ⟨i, hi, hμ⟩ := h
    calc S.w321324 m μ = (if m < S.f i then S.φ i else 0) :=
          g.w991425 (fun i => m < S.f i) S.φ hi hμ
      _ ≤ 1 := by
          split_ifs
          · exact S.w438614 i
          · exact zero_le_one
  · push_neg at h
    calc S.w321324 m μ = 0 := g.w299991 (fun i => m < S.f i) S.φ h
      _ ≤ 1 := zero_le_one

theorem v088177.w984150 {g : w566519} (S : v088177 g) {n : ℕ} (h : ∀ i, S.f i ≤ n) : w849085 n S.w321324 := by
  refine ⟨fun m => ?_, ⟨1, S.w269961⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold v088177.w321324
    apply Finset.measurable_sum
    intro i _
    by_cases hc : m < S.f i
    · simp only [hc, if_true]
      exact (Measurable.indicator measurable_const measurableSet_Ioc).const_mul _
    · simp only [hc, if_false]
      exact measurable_const
  · unfold v088177.w321324
    apply Finset.sum_le_sum
    intro i _
    split_ifs
    all_goals first | exact le_rfl | positivity | omega
  · funext μ
    unfold v088177.w321324
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg (by have := h i; omega)]

theorem w613132 {g : w566519} {L : ℕ} (t : v298554 g L) {iA w563421 : ℕ} (hK : g.K ≤ 2 * L)
    (hL : L ≤ iA) (w050955 : iA ≤ w563421) (htA : w563421 ≤ g.K) (h1 : ∀ i, iA ≤ i → i < w563421 → t.w785716 i = 1)
    (h0 : ∀ i, w563421 ≤ i → t.w785716 i = 0) : g.w771401 iA w563421 + t.w114037 iA = t.w114037 g.K := by
  funext m μ
  simp only [Pi.add_apply, v298554.w114037, w566519.w771401]
  rw [← Finset.sum_range_add_sum_Ico _ (w050955.trans htA), add_comm]
  congr 1
  have w633877 : ∀ i ∈ Finset.Ico iA g.K, t.w721853 i = if i < w563421 then 1 else 0 := by
    intro i hi
    obtain ⟨hi1, w264240⟩ := Finset.mem_Ico.mp hi
    have hz : t.w785716 (i + L) = 0 := t.zero _ (by omega)
    simp only [v298554.w721853, hz, Nat.sub_zero]
    split_ifs with hc
    · exact h1 i hi1 hc
    · exact h0 i (not_lt.mp hc)
  have hsum : ∑ i ∈ Finset.Ico iA g.K, (if m < t.w721853 i then (g.w158275 i).indicator (1 : ℝ → ℝ≥0) μ else 0) =
      ∑ i ∈ Finset.Ico iA g.K,
        (if m < (if i < w563421 then 1 else 0) then (g.w158275 i).indicator (1 : ℝ → ℝ≥0) μ else 0) :=
    Finset.sum_congr rfl fun i hi => by rw [w633877 i hi]
  rw [hsum, ← Finset.sum_Ico_consecutive _ w050955 htA]
  have w539582 : ∑ i ∈ Finset.Ico w563421 g.K,
      (if m < (if i < w563421 then 1 else 0) then (g.w158275 i).indicator (1 : ℝ → ℝ≥0) μ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (Finset.mem_Ico.mp hi).1.not_gt, if_neg (Nat.not_lt_zero m)]
  rw [w539582, add_zero]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [if_pos rfl]
    apply Finset.sum_congr rfl
    intro i hi
    rw [if_pos (Finset.mem_Ico.mp hi).2, if_pos Nat.one_pos]
  · rw [if_neg (Nat.pos_iff_ne_zero.mp hm)]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    split_ifs <;> omega

end w883580
