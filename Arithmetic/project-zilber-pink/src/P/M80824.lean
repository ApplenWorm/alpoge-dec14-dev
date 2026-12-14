module
public import P.M26888
public import P.M85450

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584

open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w554636

theorem w502122 (g : w566519) (iA : ℕ) (Q : ℝ) {m : ℕ} (hm : m ≠ 0) (μ : ℝ) :
    w564402 g iA Q m μ = 0 := by
  simp [w564402, w566519.w771401, hm]

theorem w392258 (g : w566519) (iA n : ℕ) {Q : ℝ} (hQ : 1 ≤ Q) :
    w604244 n (w564402 g iA Q) ≤ Q := by
  obtain ⟨-, -, hle, hsupp⟩ := w962778 g iA hQ
  set lo := w484201 g (iA + 1) with hlo
  set hi := w484201 g iA * Q * Real.exp (-g.η) with hhi
  have hb := g.w751549
  have w971163 : 0 < lo := mul_pos hb (Real.exp_pos _)
  have w307765 : (0 : ℝ) ≤ Q := by linarith
  have w831994 : hi ≤ lo * Q := by
    have h1 : Real.exp ((iA : ℝ) * g.η) * Real.exp (-g.η) ≤ Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith [g.w890138]
    have w959584 : 0 ≤ g.β * Q := mul_nonneg hb.le w307765
    simp only [hhi, hlo, w484201]
    calc g.β * Real.exp ((iA : ℝ) * g.η) * Q * Real.exp (-g.η)
        = g.β * Q * (Real.exp ((iA : ℝ) * g.η) * Real.exp (-g.η)) := by ring
      _ ≤ g.β * Q * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) := mul_le_mul_of_nonneg_left h1 w959584
      _ = g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) * Q := by ring
  set G : ℝ → ℝ := (Set.Ioc lo hi).indicator (fun _ => lo⁻¹) with w281082
  have w736210 : ∀ μ, 0 ≤ G μ := fun μ => Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr w971163.le) μ
  have hnn : ∀ μ, 0 ≤ (w564402 g iA Q 0 μ : ℝ) / μ := by
    intro μ
    by_cases h0 : w564402 g iA Q 0 μ = 0
    · simp [h0]
    · have hμ : 0 < μ := w971163.trans (hsupp 0 μ h0).1
      exact div_nonneg (NNReal.coe_nonneg _) hμ.le
  have w167635 : ∀ μ, (w564402 g iA Q 0 μ : ℝ) / μ ≤ G μ := by
    intro μ
    by_cases h0 : w564402 g iA Q 0 μ = 0
    · simpa [h0] using w736210 μ
    · obtain ⟨h1, h2⟩ := hsupp 0 μ h0
      have hμ : 0 < μ := w971163.trans h1
      have hmem : μ ∈ Set.Ioc lo hi := ⟨h1, h2⟩
      rw [w281082, Set.indicator_of_mem hmem]
      have ha : (w564402 g iA Q 0 μ : ℝ) ≤ 1 := by exact_mod_cast hle 0 μ
      calc (w564402 g iA Q 0 μ : ℝ) / μ ≤ 1 / μ := div_le_div_of_nonneg_right ha hμ.le
        _ ≤ 1 / lo := one_div_le_one_div_of_le w971163 h1.le
        _ = lo⁻¹ := one_div lo
  have w330732 : Integrable G := by
    rw [w281082]
    exact (integrableOn_const (by simp [Real.volume_Ioc])).integrable_indicator measurableSet_Ioc
  have w992894 : ∫ μ, G μ = volume.real (Set.Ioc lo hi) * lo⁻¹ := by
    rw [w281082, integral_indicator_const _ measurableSet_Ioc, smul_eq_mul]
  have hvol : volume.real (Set.Ioc lo hi) ≤ lo * Q := by
    rw [Real.volume_real_Ioc]
    exact max_le (by linarith) (mul_nonneg w971163.le w307765)
  have w755270 : ∫ μ in Set.Ioi (0 : ℝ), (w564402 g iA Q 0 μ : ℝ) / μ ≤ Q := by
    calc ∫ μ in Set.Ioi (0 : ℝ), (w564402 g iA Q 0 μ : ℝ) / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), G μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall hnn) w330732.integrableOn
            (Filter.Eventually.of_forall w167635)
      _ ≤ ∫ μ, G μ := setIntegral_le_integral w330732 (Filter.Eventually.of_forall w736210)
      _ = volume.real (Set.Ioc lo hi) * lo⁻¹ := w992894
      _ ≤ lo * Q * lo⁻¹ := mul_le_mul_of_nonneg_right hvol (inv_nonneg.mpr w971163.le)
      _ = Q := by field_simp
  unfold w604244
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using w307765
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
    · exact w755270
    · intro m _ hm
      simp [w502122 g iA Q hm]

end w554636

namespace w916805

theorem w874365 {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ) (α : κ) :
    w604244 sc.n (w564402 g (K.iA α) (w998438 p)) ≤ w465045 := by
  obtain ⟨-, w146387, w869645, -⟩ := w940195.w209259 K
  exact (w554636.w392258 g (K.iA α) sc.n w146387).trans w869645

end w916805

end w883580.Field.v690086.w993584
