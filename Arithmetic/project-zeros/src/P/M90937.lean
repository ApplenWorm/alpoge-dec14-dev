module

public import P.M04716
public import P.M41277
public import P.M70045
public import P.M36439

@[expose] public section

namespace w920300

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem v478720.w423961 (D : v478720 sh) (h0 : ∑ σ : G, D.v384309 0 σ = 0) {γ : ℝ}
    (hγ : ¬ w959766 (D.v384309 γ)) :
    ∃ ψ : G → ℂ, (∀ τ, ‖ψ τ‖ ≤ 1) ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ C T1 : ℝ, ∀ T u0 : ℝ, T1 ≤ T → 1 ≤ u0 →
      u0 ≤ T →
      (∀ τ, IntervalIntegrable (target γ ψ u0 T τ) volume 0 T) ∧
      (∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ, 0 < δ → δ ≤ δ0 →
        D.w874905 T δ (target γ ψ u0 T) ≤ -(κ * w089582 u0 T ^ 2) + C * (w089582 u0 T + u0)) ∧
      ∀ δ, 0 < δ → δ ≤ 1 →
        D.w172219 T δ (target γ ψ u0 T) ≤ ENNReal.ofReal (C * w089582 u0 T ^ 2) := by
  obtain ⟨ψ, hψ, w269957, w336326, C0, w217363⟩ := w983485.w393973 D h0 hγ
  obtain ⟨C1, w240611, w821773⟩ := w983485.w199773 D γ hψ
  refine ⟨ψ, hψ, Real.pi * w269957, mul_pos Real.pi_pos w336326, |Real.pi * C0| + C1, 1,
    fun T u0 _ hu0 w242323 => ?_⟩
  have w752010 : 0 < u0 := by linarith
  have w404670 : 0 ≤ T := by linarith
  obtain ⟨w512847, hS⟩ := w821773 T u0 hu0 w242323
  have hB0 : 0 ≤ w089582 u0 T :=
    (Real.log_nonneg one_le_two).trans (w983485.w684890 hu0 w242323)
  refine ⟨fun τ => ?_, ?_, fun δ hδ hδ1 => ?_⟩
  · have hc : ContinuousOn (fun u : ℝ => u0 / (u0 + u) * (1 + (ψ τ * cexp (γ * u * I)).re))
        (Set.uIcc 0 T) := by
      refine ContinuousOn.mul (continuousOn_const.div (continuousOn_const.add continuousOn_id)
        fun u hu => ?_) (Continuous.continuousOn (by fun_prop))
      rw [Set.uIcc_of_le w404670] at hu
      exact (show 0 < u0 + u by linarith [hu.1]).ne'
    refine (hc.congr fun u hu => ?_).intervalIntegrable
    rw [Set.uIcc_of_le w404670] at hu
    simp only [target, if_pos (And.intro hu.1 hu.2)]
  · obtain ⟨δ0, w522544, hδ⟩ := w512847
    refine ⟨δ0, w522544, fun δ h1 h2 => (hδ δ h1 h2).trans ?_⟩
    have hp := mul_le_mul_of_nonneg_left (w217363 u0 T w752010 w404670) Real.pi_pos.le
    have f1 : Real.pi * C0 * (w089582 u0 T + 1) ≤ |Real.pi * C0| * (w089582 u0 T + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    have f2 : (|Real.pi * C0| + C1) * (w089582 u0 T + 1) ≤
        (|Real.pi * C0| + C1) * (w089582 u0 T + u0) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e1 : Real.pi * (-(w269957 * w089582 u0 T ^ 2) + C0 * (w089582 u0 T + 1)) =
        -(Real.pi * w269957 * w089582 u0 T ^ 2) + Real.pi * C0 * (w089582 u0 T + 1) := by ring
    have e2 : (|Real.pi * C0| + C1) * (w089582 u0 T + 1) =
        |Real.pi * C0| * (w089582 u0 T + 1) + C1 * (w089582 u0 T + 1) := by ring
    linarith
  · refine (hS δ hδ hδ1).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (sq_nonneg _)

end w920300
