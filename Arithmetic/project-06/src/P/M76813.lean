import P.M51316
import P.M50576
import P.M80448
import P.M33674
import P.M02761
import P.M63563

noncomputable section
namespace w439130.w906888
open w357961 NumberField Module Polynomial

theorem w688988 : w699353 := by
  intro 𝔽 _ _ P ψ hP
  obtain ⟨J, θ, w513829, w520174, hθ, w653527, hgen⟩ := w736489 P ψ hP
  obtain ⟨hr, hd⟩ := w872043 P ψ J θ w513829 w520174 hθ w653527 hgen
  obtain ⟨β, hβ, w814361⟩ := w561361 P _ (LinearMap.charpoly_monic _) (ψ θ) hr hd
  obtain ⟨τ, hτ⟩ := w180630 P θ (w232303 P θ (ψ θ) hr hd) β hβ
  refine ⟨τ, w716502 P _ ψ J θ w513829 hθ w653527 hgen ?_⟩
  change (τ θ).coeff 0 = ψ θ
  rw [hτ, w814361]

end w439130.w906888
