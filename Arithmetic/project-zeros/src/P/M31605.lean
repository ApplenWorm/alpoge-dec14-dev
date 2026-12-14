module

public import P.M67794
public import P.M51302

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898.w797082

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w571700 {w : w883580.Field.v690086.w178017 L} {ω : v052466} {y : w.W.M.F} {x x' : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ η ε : ℝ} (hc : w728443 w ω y x e δ) (hx : ∀ P ∈ ω.S, dist (x P) (x' P) ≤ η) (hη : 0 ≤ η)
    (hle : δ + η ≤ ε) : w728443 w ω y x' e ε := by
  obtain ⟨g, hg0, w112245, hm⟩ := hc
  refine ⟨g, hg0, w112245, v052466.w953472.mono (ω := ω) hm (by linarith) fun P hP hd => ?_⟩
  have := dist_triangle (w.v040221 P y) (x P) (x' P)
  linarith [hx P hP]

end w920300.v493898.w797082
