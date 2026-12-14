import P.M57609
import P.M81580

namespace w439130.w873140
open w357961.w560388.w779380 (w646443)
open w357961.w560388.w846893 (w722469 w084218 w664217 w502878 w240864)

theorem w119621 : w553517 := by
  intro p _ ι V _ _ dep N e y y' K hy
  suffices h : w949381.w465421 p dep ((1 - e) * N) y K ≤
      (w451021 p dep N ((1 - e) * N)
        (((K.map (w300223 e)).map (G.w984794 y')).map (w124723 e))).comap
        (w722469 p dep (w357961.w080701.w702044 p) ((1 - e) * N)).subtype from fun F hF => h hF
  induction K with
  | atom a =>
    cases a with
    | t z T θ =>
      intro F hF
      have h := w403962.v823908.w265110 p dep (y z) (y' z) T T (θ * ((1 - e) * N)) (fun l _ => hy z l)
        le_rfl hF
      refine ⟨?_, F.2⟩
      change F.1 ∈ w084218 dep (w646443 p) (w664217 p (w646443 p) (y' z)) (w502878 T) (((1 - e) * θ - e + e) * N)
      rw [show ((1 - e) * θ - e + e) * N = θ * ((1 - e) * N) by ring]
      exact h
    | c ω γ =>
      intro F hF
      refine ⟨?_, F.2⟩
      change F.1 ∈ w240864 p dep (w646443 p) (fun l => (ω l : ℝ)) (((1 - e) * γ + e - e) * N)
      rw [show ((1 - e) * γ + e - e) * N = γ * ((1 - e) * N) by ring]
      exact hF
  | sup x x' ih ih' =>
    intro F hF
    exact ⟨ih hF.1, ih' hF.2⟩
  | inf x x' ih ih' =>
    exact sup_le (ih.trans (Submodule.comap_mono le_sup_left))
      (ih'.trans (Submodule.comap_mono le_sup_right))

end w439130.w873140
