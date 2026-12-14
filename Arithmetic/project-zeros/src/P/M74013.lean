module
public import P.M23050

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w523470.w405892

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080} {w779923 : w566519} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

private theorem w865644 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w883580.w849085 n a) (t : ℝ≥0) :
    w883580.w849085 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

private theorem w937080 {w779923 : w566519} {a : ℕ → ℝ → ℝ≥0} (ha : w779923.w616240 a) (t : ℝ≥0) :
    w779923.w616240 (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

theorem w672746 (H : v232698 w sc w779923 q q' p g g' top lam) :
    (∃ ζ : w551197 w sc q p, w648824.w464626 ζ) ∧ (∃ ζ : w551197 w sc q ((1 - lam) • g'), w648824.w464626 ζ) ∧
      (∃ ζ : w551197 w sc q' ((1 - lam) • g), w648824.w464626 ζ) ∧ (∃ ζ : w551197 w sc q' ((1 - lam) • g'), w648824.w464626 ζ) ∧
      (∃ ζ : w551197 w sc q ((1 - lam) • g), w648824.w464626 ζ) := by
  obtain ⟨sp, sg, w432980, -⟩ := H.w321324
  obtain ⟨w504903, tg, tg', -⟩ := H.tiles
  have hp : ∀ j μ, p j μ ≤ top j μ := fun j μ =>
    le_trans (le_add_of_nonneg_right (by positivity)) (H.le_top j μ)
  have hg' : ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact le_trans (le_add_of_nonneg_left (by positivity)) (H.le_top j μ)
  have hg : ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ => by
    refine le_trans ?_ (hg' j μ)
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (H.w131021 j μ) (by positivity)
  have w467740 := H.w746093 p sp w504903 hp
  have w980669 := H.w746093 _ (w865644 w432980 (1 - lam)) (w937080 tg' (1 - lam)) hg'
  have w421579 := H.w746093 _ (w865644 sg (1 - lam)) (w937080 tg (1 - lam)) hg
  exact ⟨w467740.2.1, w980669.2.1, w421579.2.2, w980669.2.2, w421579.2.1⟩

end w920300.v193216.w523470.w405892
