module
public import P.M64530
public import P.M46026
public import P.M67088

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
namespace v887503
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w476660 {w : w178017 L} {ω : v052466} {S G l : ℝ} (hreg : w.w913560 ω S G)
    (w011886 : ∀ P ∈ ω.S, Real.log P ≤ S) : w792711 w ω S G l := by
  intro β e q q' _ _ B err he hq hq' w985840 hB w032394 h
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have h' := w178017.v753664.v092244 hreg (w883580.v887503.w405745 hS1 w011886 he) (by simp; linarith [hreg.1.1]) hq hq'
    (fun _ => w985840) hB w032394 h
  refine w463491 w h' ?_ le_rfl
  have : S ^ 30 ≤ S ^ 45 := pow_le_pow_right₀ hS1 (by norm_num)
  linarith

end v887503
end w883580.Field.v690086
