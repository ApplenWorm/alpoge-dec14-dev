module

public import P.M78906
public import P.M52190

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244.w763012

open w883580

def w827927 {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (w018422 : η ≤ 1 / 50) (k₀ k₁ : ℤ) : w566519 :=
  ⟨h * Real.exp (k₀ * η), η, (k₁ - k₀).toNat, by positivity, hη, w018422⟩

theorem w243805 {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (w018422 : η ≤ 1 / 50) (k₀ k₁ : ℤ) (i : ℕ) (μ : ℝ) :
    μ ∈ (w827927 hh hη w018422 k₀ k₁).w158275 i ↔ 0 < μ ∧ ⌈Real.log (μ / h) / η⌉ - 1 = k₀ + i := by
  simp only [w566519.w158275, w827927, Set.mem_Ioc]
  have e1 : h * Real.exp (k₀ * η) * Real.exp (i * η) = h * Real.exp (((k₀ + i : ℤ) : ℝ) * η) := by
    rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf
  have e2 : h * Real.exp (k₀ * η) * Real.exp ((i + 1) * η) =
      h * Real.exp ((((k₀ + i : ℤ) : ℝ) + 1) * η) := by
    rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf
  rw [e1, e2, sub_eq_iff_eq_add, Int.ceil_eq_iff]
  constructor
  · rintro ⟨hl, hr⟩
    have hμ : 0 < μ := lt_trans (by positivity) hl
    refine ⟨hμ, ?_, ?_⟩
    · have := Real.log_lt_log (by positivity) hl
      rw [Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp] at this
      rw [Real.log_div hμ.ne' hh.ne', lt_div_iff₀ hη]
      push_cast at this ⊢
      linarith
    · have := Real.log_le_log hμ hr
      rw [Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp] at this
      rw [Real.log_div hμ.ne' hh.ne', div_le_iff₀ hη]
      push_cast at this ⊢
      linarith
  · rintro ⟨hμ, hl, hr⟩
    rw [Real.log_div hμ.ne' hh.ne', lt_div_iff₀ hη] at hl
    rw [Real.log_div hμ.ne' hh.ne', div_le_iff₀ hη] at hr
    push_cast at hl hr
    constructor
    · rw [← Real.exp_log hμ, ← Real.exp_log hh, ← Real.exp_add]
      exact Real.exp_lt_exp.2 (by push_cast; linarith)
    · rw [← Real.exp_log hμ, ← Real.exp_log hh, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by push_cast; linarith)

theorem w489515 (P : w189047) {m : ℕ} {k₀ k₁ : ℤ} (hP : P.v364617 m k₀ k₁) {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (w018422 : η ≤ 1 / 50) :
    w849085 m (P.w321324 h η) ∧ (∀ j μ, P.w321324 h η j μ ≤ 1) ∧
      (w827927 hh hη w018422 k₀ k₁).w616240 (P.w321324 h η) ∧
      ∀ j μ, P.w321324 h η j μ ≠ 0 → ∃ i ∈ Finset.Ico 0 (0 + (w827927 hh hη w018422 k₀ k₁).K),
        μ ∈ (w827927 hh hη w018422 k₀ k₁).w158275 i := by
  obtain ⟨hanti, hle, w579418, hsupp⟩ := hP
  have hsup : ∀ j μ, P.w321324 h η j μ ≠ 0 → ∃ i < (w827927 hh hη w018422 k₀ k₁).K,
      μ ∈ (w827927 hh hη w018422 k₀ k₁).w158275 i := by
    intro j μ w713276
    unfold w189047.w321324 at w713276
    split_ifs at w713276 with hμ
    · obtain ⟨w532320, w578897⟩ := hsupp j _ w713276
      refine ⟨(⌈Real.log (μ / h) / η⌉ - 1 - k₀).toNat, ?_, ?_⟩
      · show _ < (k₁ - k₀).toNat
        omega
      · rw [w243805]
        exact ⟨hμ, by omega⟩
    · exact absurd rfl w713276
  have w399561 : ∀ j μ, P.w321324 h η j μ ≤ 1 := by
    intro j μ
    unfold w189047.w321324
    split_ifs
    · exact hle _ _
    · exact zero_le_one
  refine ⟨⟨fun j => ?_, ⟨1, w399561⟩, fun j μ => ?_, fun j hj => ?_⟩, w399561, ⟨?_, ?_⟩, ?_⟩
  · have hc : Measurable fun μ : ℝ => ⌈Real.log (μ / h) / η⌉ :=
      Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η)
    unfold w189047.w321324
    exact Measurable.ite measurableSet_Ioi ((measurable_of_countable fun k : ℤ => P j (k - 1)).comp hc)
      measurable_const
  · unfold w189047.w321324
    split_ifs
    · exact hanti _ (Nat.le_succ j)
    · exact le_rfl
  · funext μ
    unfold w189047.w321324
    split_ifs
    · exact w579418 _ _ hj
    · rfl
  · intro j i _ μ hμ μ' hμ'
    rw [w243805] at hμ hμ'
    unfold w189047.w321324
    rw [if_pos hμ.1, if_pos hμ'.1, hμ.2, hμ'.2]
  · intro j μ hoff
    by_contra w713276
    obtain ⟨i, hi, hμ⟩ := hsup j μ w713276
    exact hoff i hi hμ
  · intro j μ w713276
    obtain ⟨i, hi, hμ⟩ := hsup j μ w713276
    exact ⟨i, Finset.mem_Ico.2 ⟨Nat.zero_le _, by simpa using hi⟩, hμ⟩

end w920300.w502244.w763012
