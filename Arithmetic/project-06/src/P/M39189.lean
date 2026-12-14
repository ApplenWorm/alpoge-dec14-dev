import P.M40062
import P.M69347

noncomputable section
namespace w439130.w906888
open NumberField Polynomial w439130.D

variable {F : Type} [Field F] [NumberField F]

theorem w602543 : 1 ≤ w697787 F := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hl := Real.log_nonneg hd
  have hr := w904142 F
  unfold w697787
  nlinarith

theorem w340527 (G : (w387038 F)[X]) (α β : F) (lam : w387038 F) : 0 ≤ w255201 G α β lam := by
  have h₀ : ∀ x : F, 0 ≤ w351061.ht x := fun x => by
    unfold w351061.ht
    exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have h₁ : ∀ P : w387038 F, 0 ≤ v088786 P := fun P => by
    unfold v088786
    exact Finset.sum_nonneg fun _ _ => h₀ _
  have h₂ : 0 ≤ v152075 G := by
    unfold v152075
    exact Finset.sum_nonneg fun _ _ => h₁ _
  unfold w255201
  linarith [h₀ α, h₀ β, h₁ lam]

end w439130.w906888
