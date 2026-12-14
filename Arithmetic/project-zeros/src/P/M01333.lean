module

public import P.M82553

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w108736

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.w209100 w920300.Filter w920300.Filter.w052702

private theorem w455981 {r : ℕ} (f : ℝ → ℝ≥0) (i : Fin (r + 1)) (m : ℕ) (μ : ℝ) :
    v993865 r r f i m μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * (if m < r then f μ else 0) := by
  simp only [v993865, w883580.Cone.w398937, Pi.smul_apply, nsmul_eq_mul]
  split_ifs <;> simp

private theorem w159109 {r n : ℕ} (hrn : r ≤ n) {f : ℝ → ℝ≥0} (hf : Measurable f) (a : ℝ≥0)
    (w741467 : ∀ μ, f μ ≤ a) : w192414 n (v993865 r r f) := by
  intro i
  refine ⟨fun m => ?_, ⟨r * a, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · rw [show v993865 r r f i m = fun μ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * (if m < r then f μ else 0) from
      funext (w455981 f i m)]
    by_cases h : m < r
    · simp only [h, ↓reduceIte]
      exact measurable_const.mul hf
    · simp only [h, ↓reduceIte]
      exact measurable_const
  · rw [w455981]
    refine mul_le_mul' (by exact_mod_cast Nat.sub_le r i) ?_
    split_ifs
    · exact w741467 μ
    · exact zero_le
  · rw [w455981, w455981]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · funext μ
    rw [w455981]
    have h : ¬ m < r := by omega
    simp [h]

private theorem w965373 (p : ℕ) {r : ℕ} (f : ℝ → ℝ≥0) : w518834 p (v993865 r r f) := by
  intro i j μ _
  rw [w455981, w455981]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  exact_mod_cast (by simp only [Fin.val_succ, Fin.coe_castSucc]; omega :
    r - ((i.succ : Fin (r + 1)) : ℕ) ≤ r - ((i.castSucc : Fin (r + 1)) : ℕ))

theorem w926201 {p : ℕ} [Fact p.Prime] {r n : ℕ} (hrn : r ≤ n) {𝒥 : Set ℝ} (w117811 : MeasurableSet 𝒥)
    (a : ℝ≥0) (k : ℕ) :
    w192414 n (v993865 r r (w387158 a k 𝒥)) ∧ w518834 p (v993865 r r (w387158 a k 𝒥)) ∧
      w192414 n (v993865 r r (w812868 a k 𝒥)) ∧ w518834 p (v993865 r r (w812868 a k 𝒥)) ∧
      w118923 p (fun μ => ((k : ℝ) * μ).toNNReal) (v993865 r r (w387158 a k 𝒥)) ∧
      (k = 0 → v993865 r r (w387158 a k 𝒥) = 0) ∧
      v993865 r r (w387158 a k 𝒥) + v993865 r r (w812868 a k 𝒥) = a • v993865 r r (𝒥.indicator fun _ => (1 : ℝ≥0)) ∧
      Measurable (w387158 a k 𝒥) ∧ Measurable (w812868 a k 𝒥) := by
  classical
  have w672386 : Measurable (w387158 a k 𝒥) :=
    (measurable_const.min (measurable_const.mul measurable_id).real_toNNReal).indicator w117811
  have hrm : Measurable (w812868 a k 𝒥) :=
    (measurable_const.sub (measurable_const.mul measurable_id).real_toNNReal).indicator w117811
  have hca : ∀ μ, w387158 a k 𝒥 μ ≤ a := by
    intro μ
    rw [w387158, Set.indicator_apply]
    split_ifs
    · exact min_le_left _ _
    · exact zero_le
  have w960916 : ∀ μ, w387158 a k 𝒥 μ ≤ ((k : ℝ) * μ).toNNReal := by
    intro μ
    rw [w387158, Set.indicator_apply]
    split_ifs
    · exact min_le_right _ _
    · exact zero_le
  have hra : ∀ μ, w812868 a k 𝒥 μ ≤ a := by
    intro μ
    rw [w812868, Set.indicator_apply]
    split_ifs
    · exact tsub_le_self
    · exact zero_le
  refine ⟨w159109 hrn w672386 a hca, w965373 p _, w159109 hrn hrm a hra, w965373 p _, ?_, ?_, ?_,
    w672386, hrm⟩
  · intro i j μ _
    rw [w455981, w455981]
    have hi : r - ((i.castSucc : Fin (r + 1)) : ℕ) = r - ((i.succ : Fin (r + 1)) : ℕ) + 1 := by
      have := i.isLt
      simp only [Fin.val_succ, Fin.coe_castSucc]
      omega
    rw [hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine add_le_add le_rfl ?_
    split_ifs
    · exact w960916 μ
    · exact zero_le
  · rintro rfl
    funext i j μ
    rw [w455981]
    simp [w387158, min_eq_right (zero_le : (0 : ℝ≥0) ≤ a)]
  · funext i j μ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [w455981, w455981, w455981]
    have key : w387158 a k 𝒥 μ + w812868 a k 𝒥 μ = a * 𝒥.indicator (fun _ => (1 : ℝ≥0)) μ := by
      by_cases h : μ ∈ 𝒥
      · simp only [w387158, w812868, Set.indicator_of_mem h, mul_one]
        rw [add_comm]
        exact tsub_add_min
      · simp [w387158, w812868, h]
    split_ifs
    · rw [← mul_add, key]
      ring
    · simp

end w920300.Filter.w108736
