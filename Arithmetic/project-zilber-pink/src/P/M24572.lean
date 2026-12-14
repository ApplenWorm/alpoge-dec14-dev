module
public import P.M41901
public import P.M28970
public import P.M64688

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped BigOperators
namespace w883580.w074066
open w357961

private theorem w314966 {g : w566519} {i j : ℕ} {μ μ' : ℝ} (hμ : μ ∈ g.w158275 i) (hμ' : μ' ∈ g.w158275 j)
    (h : μ ≤ μ') : i ≤ j := by
  simp only [w566519.w158275, Set.mem_Ioc] at hμ hμ'
  have h1 : g.β * Real.exp (i * g.η) < g.β * Real.exp ((j + 1) * g.η) := by linarith [hμ.1, hμ'.2]
  have h2 : Real.exp (i * g.η) < Real.exp ((j + 1) * g.η) := lt_of_mul_lt_mul_left h1 g.w751549.le
  rw [Real.exp_lt_exp] at h2
  have h3 : (i : ℝ) < j + 1 := lt_of_mul_lt_mul_right h2 g.w890138.le
  exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast h3)

private theorem w915471 {g : w566519} {μ : ℝ} (hμ : g.β < μ) : ∃ i : ℕ, μ ∈ g.w158275 i := by
  have hpos : 0 < Real.log (μ / g.β) / g.η :=
    div_pos (Real.log_pos ((one_lt_div g.w751549).mpr hμ)) g.w890138
  set x := Real.log (μ / g.β) / g.η with hx
  have hn : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨⌈x⌉₊ - 1, ?_⟩
  have hcast : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hlt : (⌈x⌉₊ : ℝ) - 1 < x := by linarith [Nat.ceil_lt_add_one hpos.le]
  have hle : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have w463900 : Real.log (μ / g.β) = x * g.η := by rw [hx]; field_simp [g.w890138.ne']
  have w421773 : μ = g.β * Real.exp (x * g.η) := by
    rw [← w463900, Real.exp_log (div_pos (g.w751549.trans hμ) g.w751549)]; field_simp [g.w751549.ne']
  simp only [w566519.w158275, Set.mem_Ioc, hcast]
  constructor
  · rw [w421773]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hlt g.w890138)) g.w751549
  · rw [w421773]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ g.w890138.le))
      g.w751549.le
    linarith

private theorem w739134 {g : w566519} {L : ℕ} (t : v298554 g L) {i : ℕ} {μ : ℝ} (hβ : g.β < μ)
    (hμ : μ ∈ g.w158275 i) : t.w024352 μ = t.w785716 i := by
  unfold v298554.w024352
  simp only [show ¬μ ≤ g.β from not_le.mpr hβ, ↓reduceIte]
  by_cases hi : i < g.K
  · rw [Finset.sum_eq_single i]
    · simp [Set.indicator_of_mem hμ]
    · intro j _ hji
      have : μ ∉ g.w158275 j := fun hj =>
        hji (le_antisymm (w314966 hj hμ le_rfl) (w314966 hμ hj le_rfl))
      simp [Set.indicator_of_notMem this]
    · intro h; exact absurd (Finset.mem_range.mpr hi) h
  · rw [t.zero i (not_lt.mp hi), Nat.cast_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have : μ ∉ g.w158275 j := fun hmem => by
      have := le_antisymm (w314966 hmem hμ le_rfl) (w314966 hμ hmem le_rfl)
      exact hi (this ▸ Finset.mem_range.mp hj)
    simp [Set.indicator_of_notMem this]

private theorem w434637 {g : w566519} {L : ℕ} (t : v298554 g L) (μ : ℝ) :
    ∃ i : ℕ, t.w024352 μ = t.w785716 i ∧ (g.β < μ → μ ∈ g.w158275 i) := by
  by_cases hβ : μ ≤ g.β
  · exact ⟨0, by simp [v298554.w024352, hβ], fun h => absurd hβ (not_le.mpr h)⟩
  · obtain ⟨i, hi⟩ := w915471 (not_le.mp hβ)
    exact ⟨i, w739134 t (not_le.mp hβ) hi, fun _ => hi⟩

theorem w596009 {g : w566519} {L : ℕ} (t : v298554 g L) : Antitone t.w024352 := by
  intro μ μ' h
  obtain ⟨j, hj, hj'⟩ := w434637 t μ'
  rw [hj]
  by_cases hβ : μ ≤ g.β
  · rw [show t.w024352 μ = t.w785716 0 by simp [v298554.w024352, hβ]]
    exact_mod_cast t.anti (Nat.zero_le j)
  · have hβ' : g.β < μ := not_le.mp hβ
    obtain ⟨i, hi⟩ := w915471 hβ'
    rw [w739134 t hβ' hi]
    exact_mod_cast t.anti (w314966 hi (hj' (hβ'.trans_le h)) h)

theorem w136199 {g : w566519} {L : ℕ} (t : v298554 g L) (μ : ℝ) :
    0 ≤ t.w024352 μ ∧ t.w024352 μ ≤ t.n := by
  obtain ⟨i, hi, -⟩ := w434637 t μ
  rw [hi]
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast t.anti (Nat.zero_le i)⟩

theorem w535309 {g : w566519} {L : ℕ} (t : v298554 g L) {w563421 : ℕ} (htA : w563421 < g.K)
    (h0 : ∀ i, w563421 ≤ i → t.w785716 i = 0) {μ : ℝ} (hμ : g.β * Real.exp (g.K * g.η) ≤ μ) : t.w024352 μ = 0 := by
  have hK : 1 ≤ g.K := by omega
  have hβ : g.β < μ := by
    refine lt_of_lt_of_le ?_ hμ
    have : 1 < Real.exp (g.K * g.η) :=
      by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (mul_pos (by exact_mod_cast hK) g.w890138)
    nlinarith [g.w751549]
  obtain ⟨i, hi⟩ := w915471 hβ
  rw [w739134 t hβ hi]
  have w264240 := hi.2
  have h2 : g.β * Real.exp (g.K * g.η) ≤ g.β * Real.exp ((i + 1) * g.η) := hμ.trans w264240
  have h3 : Real.exp (g.K * g.η) ≤ Real.exp ((i + 1) * g.η) := le_of_mul_le_mul_left h2 g.w751549
  rw [Real.exp_le_exp] at h3
  have h4 : (g.K : ℝ) ≤ i + 1 := le_of_mul_le_mul_right h3 g.w890138
  have h5 : g.K ≤ i + 1 := by exact_mod_cast h4
  rw [h0 i (by omega), Nat.cast_zero]


theorem w124278 (N : ℕ) {Z : ℝ} (w512847 : 1 ≤ Z) :
    ∑ P ∈ (Finset.Icc N ⌊Z⌋₊).subtype Nat.Prime, Real.log ((P : ℕ) : ℝ) ≤ 2 * Z ∧
      ∑ P ∈ (Finset.Icc N ⌊Z⌋₊).subtype Nat.Prime, Real.log ((P : ℕ) : ℝ) / ((P : ℕ) : ℝ) ≤
        2 * Real.log Z + 2 := by
  have hsub : ((Finset.Icc N ⌊Z⌋₊).filter Nat.Prime) ⊆ (Finset.Ioc 0 ⌊Z⌋₊).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨hp.2.pos, hp.1.2⟩, hp.2⟩
  rw [Finset.sum_subtype_eq_sum_filter (f := fun p : ℕ => Real.log (p : ℝ)),
    Finset.sum_subtype_eq_sum_filter (f := fun p : ℕ => Real.log (p : ℝ) / (p : ℝ))]
  constructor
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_) (w093529 (by linarith))
    intro p hp _
    exact Real.log_natCast_nonneg p
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_) (w030446 w512847)
    intro p hp _
    exact div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)

theorem w234436 {c m vr Z : ℝ} (hc : 0 < c) (hm : 1 ≤ m) (w012822 : 0 < vr) :
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, Real.log p *
        (w873176 (m ^ 2 / p) / m ^ 2 - w873176 (vr * m ^ 2 / p) / (vr * m ^ 2)) ≤
      ∑ P ∈ (Finset.Icc ⌈8 * c * m⌉₊ ⌊Z⌋₊).subtype Nat.Prime, Real.log ((P : ℕ) : ℝ) *
        (w873176 (m ^ 2 / ((P : ℕ) : ℝ)) / m ^ 2 -
          w873176 (vr * m ^ 2 / ((P : ℕ) : ℝ)) / (vr * m ^ 2)) +
        16 * c * (4 + 2 * Real.log m) / m := by
  set κ := w873176 with w493070
  set N := ⌈8 * c * m⌉₊ with hN
  have w304552 : 0 < m ^ 2 := by positivity
  rw [Finset.sum_subtype_eq_sum_filter (f := fun p : ℕ => Real.log (p : ℝ) *
    (κ (m ^ 2 / (p : ℝ)) / m ^ 2 - κ (vr * m ^ 2 / (p : ℝ)) / (vr * m ^ 2)))]
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime) (fun p => N ≤ p)]
  have e1 : ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => N ≤ p) =
      (Finset.Icc N ⌊Z⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Iic]
    tauto
  rw [e1]
  have w740289 := w928143 (κ := κ)
    (fun y hy => ⟨w273368 hy.le, w906806 hy⟩) hc hm
  have hsub : ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => ¬ N ≤ p) ⊆
      (Finset.Ioo 0 N).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Iic, not_le] at hp ⊢
    exact ⟨⟨hp.1.2.pos, hp.2⟩, hp.1.2⟩
  have h2 : ∑ p ∈ ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => ¬ N ≤ p),
      Real.log (p : ℝ) * (κ (m ^ 2 / (p : ℝ)) / m ^ 2 - κ (vr * m ^ 2 / (p : ℝ)) / (vr * m ^ 2)) ≤
      ∑ p ∈ (Finset.Ioo 0 N).filter Nat.Prime, Real.log (p : ℝ) * (κ (m ^ 2 / (p : ℝ)) / m ^ 2) := by
    refine le_trans (Finset.sum_le_sum fun p _ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
    · refine mul_le_mul_of_nonneg_left (sub_le_self _ ?_) (Real.log_natCast_nonneg p)
      exact div_nonneg (w273368 (by positivity)) (by positivity)
    · intro p _ _
      exact mul_nonneg (Real.log_natCast_nonneg p)
        (div_nonneg (w273368 (by positivity)) w304552.le)
  linarith


end w883580.w074066
