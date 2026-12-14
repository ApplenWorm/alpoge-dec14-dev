module

public import P.M13559
public import P.M23326

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w928397
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem v867707 {E : w541013 L} (F : E.w168529) :
    ∀ {m : ℕ} (C : w131897 → Fin m), w369767 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      w704569 C (fun ω => (F.X.V ω, F.X.A ω)) →
      w704569 (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      w321216 F ⊞₂ w883766 F C = w125063 F := by
  intro m C hU hC w320070
  rw [w721761.w227621 F C hU hC w320070, w721761.w781180 F]
  unfold w381257
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [Finset.mem_toList, Finset.mem_range] at hj
  rw [w721761.w715548 F C hC w320070 hj]

end w920300.w541013.w928397

end
