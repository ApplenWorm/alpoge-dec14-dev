module
public import P.M52630
import P.M59562

@[expose] public section

noncomputable section

namespace w439130.w611278

open MeasureTheory Matrix

private def w181000 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (w837989 : (Fin g → ℝ) × (Fin g → ℝ)) : Fin g → ℂ :=
  (fun j => (w837989.1 j : ℂ)) + τ *ᵥ fun j => (w837989.2 j : ℂ)

private theorem w047099 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    Continuous (w181000 τ) := by
  unfold w181000
  refine (continuous_pi fun j => Complex.continuous_ofReal.comp
    ((continuous_apply j).comp continuous_fst)).add
    (continuous_const.matrix_mulVec (continuous_pi fun j => Complex.continuous_ofReal.comp
      ((continuous_apply j).comp continuous_snd)))

private theorem w359528 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (r : ℝ) :
    w997552 τ r ⊆ w181000 τ ''
      (Set.Icc (0 : Fin g → ℝ) (fun _ => r) ×ˢ Set.Icc (0 : Fin g → ℝ) (fun _ => r)) := by
  rintro z ⟨p, q, hpq, rfl⟩
  refine ⟨(p, q), ⟨⟨fun j => (hpq j).1.1, fun j => (hpq j).1.2.le⟩,
    ⟨fun j => (hpq j).2.1, fun j => (hpq j).2.2.le⟩⟩, rfl⟩

theorem w630871 : w580449 := by
  intro g τ r hτ
  refine ⟨w429382.w109628 hτ r, ?_⟩
  have hK : IsCompact (w181000 τ ''
      (Set.Icc (0 : Fin g → ℝ) (fun _ => r) ×ˢ Set.Icc (0 : Fin g → ℝ) (fun _ => r))) :=
    (isCompact_Icc.prod isCompact_Icc).image (w047099 τ)
  exact (measure_mono (w359528 τ r)).trans_lt hK.measure_lt_top

end w439130.w611278
