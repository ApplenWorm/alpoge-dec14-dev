import P.M18148
import P.M60710
set_option autoImplicit false

noncomputable section
open MeasureTheory Topology MvPolynomial

namespace w675311

theorem w590249 : v119115 → w271827 → w418408 → w066599 → w963489 := by
  intro _ w787435 null w187845 k L ι _ _ _ _ _ _ B _ z D g fg tb du w510753
  by_cases w586492 : g = 0
  · exact ⟨0, fun V Θ _ => by simp [w586492]⟩
  obtain ⟨Δ, q, m, u, a, R, w024994, cd, fr⟩ := w187845 k L ι B z D g fg tb du w510753 w586492
  refine w643346.v044035 z g (aeval z Δ) u a R (fun w => eval w (map (algebraMap k ℂ) Δ)) (fun φ => ?_) (fun W U => w787435 ι W U _ m) (fun U => null ι U _ fun e =>
    w024994 (map_injective _ (algebraMap k ℂ).injective (e.trans (map_zero _).symm))) cd fr
  exact (eval_map _ _ _).trans (comp_aeval_apply z φ Δ).symm

end w675311
