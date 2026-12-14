module

public import P.M63071

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w058697.w398332

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

theorem w149304 {g : w566519} {i₀ kl w202795 m k d n : ℕ} (hK : i₀ + w202795 ≤ g.K) (hmn : m ≤ n)
    (w453312 : k + (d + 1) = m) {row : ℕ} (w908846 : row ≤ k) :
    w883580.w849085 n (w570461 m k (w958551 g i₀ kl w202795 m d) row) ∧ w883580.w849085 n (w847949 (w958551 g i₀ kl w202795 m d) row) ∧
      g.w616240 (w570461 m k (w958551 g i₀ kl w202795 m d) row) ∧ g.w616240 (w847949 (w958551 g i₀ kl w202795 m d) row) := by
  classical
  obtain ⟨⟨htm, -, w321868, w285409⟩, ⟨htc, hto⟩, w669565⟩ := w002319 (kl := kl) hK hmn d row
  obtain ⟨-, -, -, hbl, -⟩ := w606187 (g := g) (i₀ := i₀) (kl := kl) (w202795 := w202795) w453312 w908846
  have w411156 := (w036835 (kl := kl) (k := m) (row := row) hK hmn).2.2
  have w399561 : ∀ j μ, w958551 g i₀ kl w202795 m d row j μ ≤ 1 := fun j μ =>
    (w669565 j μ).trans (by rcases w411156 j μ with h | h <;> simp [h])
  have w974735 : ∀ j μ, w958551 g i₀ kl w202795 m d row (j + 1) μ = 1 → w958551 g i₀ kl w202795 m d row j μ = 1 := by
    intro j μ h
    have h' := w321868 j μ
    rw [h] at h'
    exact le_antisymm (w399561 j μ) h'
  refine ⟨⟨fun j => ?_, ⟨w559094 m k, hbl⟩, fun j μ => ?_, fun j hj => ?_⟩,
    ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩,
    ⟨fun j i hi μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩,
    ⟨fun j i hi μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩⟩
  · exact Measurable.ite (p := fun μ => w958551 g i₀ kl w202795 m d row j μ = 1)
      (htm j (measurableSet_singleton 1)) measurable_const (htm j)
  · by_cases h1 : w958551 g i₀ kl w202795 m d row j μ = 1
    · calc w570461 m k (w958551 g i₀ kl w202795 m d) row (j + 1) μ ≤ w559094 m k := hbl _ _
        _ = w570461 m k (w958551 g i₀ kl w202795 m d) row j μ := by simp [w570461, h1]
    · have h2 : w958551 g i₀ kl w202795 m d row (j + 1) μ ≠ 1 := fun h => h1 (w974735 j μ h)
      simpa [w570461, h1, h2] using w321868 j μ
  · funext μ
    simp [w570461, w285409 j hj]
  · exact Measurable.ite (p := fun μ => w958551 g i₀ kl w202795 m d row j μ = 1)
      (htm j (measurableSet_singleton 1)) measurable_const measurable_const
  · simp only [w847949]
    split_ifs <;> simp
  · by_cases h2 : w958551 g i₀ kl w202795 m d row (j + 1) μ = 1
    · simp [w847949, h2, w974735 j μ h2]
    · simp [w847949, h2]
  · funext μ
    simp [w847949, w285409 j hj]
  · simp only [w570461]
    rw [htc j i hi μ hμ μ' hμ']
  · simp [w570461, hto j μ hμ]
  · simp only [w847949]
    rw [htc j i hi μ hμ μ' hμ']
  · simp [w847949, hto j μ hμ]

end w920300.v193216.w058697.w398332
