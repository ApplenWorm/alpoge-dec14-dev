module

public import P.M71440
public import P.M78906

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.v599355.w594127.w255512

theorem w650219 (P : w189047) (θ : ℝ≥0) (h η : ℝ) :
    (w134067 P θ).w321324 h η = fun j μ => min (P.w321324 h η j μ) θ := by
  funext j μ
  simp only [w189047.w321324, w134067]
  split_ifs <;> simp

theorem w562361 (P : w189047) (θ : ℝ≥0) (h η : ℝ) :
    (w620148 P θ).w321324 h η = fun j μ => P.w321324 h η j μ - θ := by
  funext j μ
  simp only [w189047.w321324, w620148]
  split_ifs <;> simp

theorem w906014 (c : ℝ≥0) (P : w189047) (h η : ℝ) : (w503295 c P).w321324 h η = c • P.w321324 h η := by
  funext j μ
  simp only [w189047.w321324, w503295, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem w819292 (P P' : w189047) (h η : ℝ) :
    (w503295 (1 / 2) (P + P')).w321324 h η = (1 / 2 : ℝ≥0) • (P.w321324 h η + P'.w321324 h η) := by
  funext j μ
  simp only [w189047.w321324, w503295, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs <;> simp

theorem w735198 (P : w189047) (θ : ℝ≥0) (h η : ℝ) :
    (w503295 (1 / 2) (P + w134067 P θ)).w321324 h η =
      (1 / 2 : ℝ≥0) • (P.w321324 h η + fun j μ => min (P.w321324 h η j μ) θ) := by
  rw [w819292, w650219]

theorem w395411 (P : w189047) (θ : ℝ≥0) (h η : ℝ) :
    (w503295 (1 / 2) (P + w620148 P θ)).w321324 h η =
      (1 / 2 : ℝ≥0) • (P.w321324 h η + fun j μ => P.w321324 h η j μ - θ) := by
  rw [w819292, w562361]

variable {P P' : w189047} {m : ℕ} {k₀ k₁ : ℤ}

theorem w189786 (hP : P.v364617 m k₀ k₁) (θ : ℝ≥0) : (w134067 P θ).v364617 m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k w713276 => ?_⟩
  · simp only [w134067]
    exact min_le_min (h1 k hjj') le_rfl
  · exact (min_le_left _ _).trans (h2 j k)
  · simp [w134067, h3 j k hj]
  · refine h4 j k fun h0 => w713276 ?_
    simp [w134067, h0]

theorem w791517 (hP : P.v364617 m k₀ k₁) (θ : ℝ≥0) : (w620148 P θ).v364617 m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k w713276 => ?_⟩
  · simp only [w620148]
    exact tsub_le_tsub_right (h1 k hjj') θ
  · exact tsub_le_self.trans (h2 j k)
  · simp [w620148, h3 j k hj]
  · refine h4 j k fun h0 => w713276 ?_
    simp [w620148, h0]

theorem w820370 (hP : P.v364617 m k₀ k₁) {c : ℝ≥0} (hc : c ≤ 1) : (w503295 c P).v364617 m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k w713276 => ?_⟩
  · simp only [w503295]
    exact mul_le_mul' le_rfl (h1 k hjj')
  · simp only [w503295]
    calc c * P j k ≤ 1 * 1 := mul_le_mul' hc (h2 j k)
      _ = 1 := one_mul 1
  · simp [w503295, h3 j k hj]
  · refine h4 j k fun h0 => w713276 ?_
    simp [w503295, h0]

theorem w477993 (hP : P.v364617 m k₀ k₁) (hP' : P'.v364617 m k₀ k₁) : (w503295 (1 / 2) (P + P')).v364617 m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  obtain ⟨w860464, h2', w977972, w110434⟩ := hP'
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k w713276 => ?_⟩
  · simp only [w503295, Pi.add_apply]
    exact mul_le_mul' le_rfl (add_le_add (h1 k hjj') (w860464 k hjj'))
  · have a1 := h2 j k
    have a2 := h2' j k
    simp only [w503295, Pi.add_apply]
    rw [← NNReal.coe_le_coe] at a1 a2 ⊢
    push_cast at a1 a2 ⊢
    linarith
  · simp [w503295, h3 j k hj, w977972 j k hj]
  · by_cases h0 : P j k = 0
    · refine w110434 j k fun w918091 => w713276 ?_
      simp [w503295, h0, w918091]
    · exact h4 j k h0

end w920300.v599355.w594127.w255512
