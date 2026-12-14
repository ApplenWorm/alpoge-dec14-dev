module

public import P.M52190
public import P.M44762

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w188464

open w883580

def w892592 (g : w566519) (lo hi : ℕ) : Set ℝ :=
  Set.Ioc (g.β * Real.exp ((lo : ℝ) * g.η)) (g.β * Real.exp ((hi : ℝ) * g.η))

theorem w427885 {g : w566519} {lo hi i : ℕ} {μ : ℝ} (hμ : μ ∈ g.w158275 i) :
    μ ∈ w892592 g lo hi ↔ lo ≤ i ∧ i < hi := by
  unfold w566519.w158275 at hμ
  unfold w892592
  obtain ⟨h1, h2⟩ := hμ
  have hβ := g.w751549
  have hη := g.w890138
  constructor
  · rintro ⟨h3, h4⟩
    constructor
    · by_contra hc
      have hc' : ((i : ℝ) + 1) ≤ lo := by exact_mod_cast (by omega : i + 1 ≤ lo)
      have : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((lo : ℝ) * g.η) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc' hη.le)
      nlinarith
    · by_contra hc
      have hc' : (hi : ℝ) ≤ i := by exact_mod_cast (by omega : hi ≤ i)
      have : Real.exp ((hi : ℝ) * g.η) ≤ Real.exp ((i : ℝ) * g.η) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc' hη.le)
      nlinarith
  · rintro ⟨hlo, hhi⟩
    have hl : (lo : ℝ) ≤ i := by exact_mod_cast hlo
    have hh : (i : ℝ) + 1 ≤ hi := by exact_mod_cast (by omega : i + 1 ≤ hi)
    have e1 : Real.exp ((lo : ℝ) * g.η) ≤ Real.exp ((i : ℝ) * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hl hη.le)
    have e2 : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((hi : ℝ) * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hh hη.le)
    constructor <;> nlinarith

theorem w299764 (g : w566519) (lo L : ℕ) :
    w892592 g lo (lo + L) ⊆ ⋃ k ∈ Finset.Ico lo (lo + L), g.w158275 k := by
  induction L with
  | zero =>
    intro μ hμ
    unfold w892592 at hμ
    obtain ⟨h1, h2⟩ := hμ
    simp only [Nat.add_zero] at h2
    linarith
  | succ L ih =>
    intro μ hμ
    unfold w892592 at hμ
    obtain ⟨h1, h2⟩ := hμ
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_Ico]
    by_cases w283896 : μ ≤ g.β * Real.exp (((lo + L : ℕ) : ℝ) * g.η)
    · have := ih ⟨h1, w283896⟩
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_Ico] at this
      obtain ⟨k, hk, hk'⟩ := this
      exact ⟨k, ⟨hk.1, by omega⟩, hk'⟩
    · refine ⟨lo + L, ⟨by omega, by omega⟩, ?_⟩
      unfold w566519.w158275
      refine ⟨lt_of_not_ge w283896, ?_⟩
      have : ((lo + (L + 1) : ℕ) : ℝ) = ((lo + L : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [this] at h2
      exact h2

theorem w472689 (g : w566519) (lo hi : ℕ) : MeasurableSet (w892592 g lo hi) := measurableSet_Ioc

theorem w447364 {I : Set ℝ} (hI : MeasurableSet I) (m : ℕ) :
    w849085 m (Cone.w398937 m (I.indicator fun _ => (1 : ℝ≥0))) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold Cone.w398937
    split_ifs
    · exact measurable_const.indicator hI
    · exact measurable_const
  · unfold Cone.w398937
    split_ifs
    · exact Set.indicator_le_self' (fun _ _ => zero_le_one) μ
    · exact zero_le_one
  · unfold Cone.w398937
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega) h2
    · exact zero_le'
    · exact le_rfl
  · unfold Cone.w398937
    rw [if_neg (by omega)]

theorem w591345 (I : Set ℝ) (m : ℕ) : ∀ j μ, Cone.w398937 m (I.indicator fun _ => (1 : ℝ≥0)) j μ ≤ 1 := by
  intro j μ
  unfold Cone.w398937
  split_ifs
  · exact Set.indicator_le_self' (fun _ _ => zero_le_one) μ
  · exact zero_le_one

theorem w828826 (g : w566519) (m lo hi : ℕ) (hlh : lo ≤ hi) (hK : hi ≤ g.K) :
    g.w616240 (Cone.w398937 m ((w892592 g lo hi).indicator fun _ => (1 : ℝ≥0))) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · unfold Cone.w398937
    split_ifs
    · by_cases h : lo ≤ i ∧ i < hi
      · rw [Set.indicator_of_mem ((w427885 hμ).2 h), Set.indicator_of_mem ((w427885 hμ').2 h)]
      · rw [Set.indicator_of_notMem (fun h' => h ((w427885 hμ).1 h')),
          Set.indicator_of_notMem (fun h' => h ((w427885 hμ').1 h'))]
    · rfl
  · unfold Cone.w398937
    split_ifs
    · apply Set.indicator_of_notMem
      intro w660186
      obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le hlh
      have := w299764 g lo L w660186
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_Ico] at this
      obtain ⟨k, hk, hk'⟩ := this
      exact hμ k (by omega) hk'
    · rfl

end w920300.Filter.w188464
