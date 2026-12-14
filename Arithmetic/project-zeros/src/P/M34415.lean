module

public import P.M37836
public import P.M17198
public import P.M89846

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w262893.w202097
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : w541013 L}

theorem w439389 (E : w541013 L) (F : E.w168529) (j : ℕ) (hj : j < F.S.r) :
    (w603824 F j, w603824 F j) ∈ w156205 E.ℛ E.g := by
  have h := F.X.w405995
  have h1 := w063112.w949131 h
  have h2 := w063112.w949131 h1
  have hU : w369767 fun ω => F.X.U ω := w063112.w949131 h2
  have w141772 : w369767 fun ω => F.X.U ω ⟨j, hj⟩ := v493898.w008961.w684230 hU ⟨j, hj⟩
  refine ⟨F.m', F.S.w245590, inferInstance, F.e j, F.e j, fun ω => F.X.U ω ⟨j, hj⟩,
    le_trans F.w562341 F.w206267, F.w881334, w346616.w205903.w608962 F j, w346616.w205903.w608962 F j, F.w243707, w141772, ?_⟩
  rw [w603824, dif_pos hj]

end w920300.w541013.w262893.w202097

end
