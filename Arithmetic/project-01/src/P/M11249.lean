import P.M68155
import P.M19976

namespace w595962

theorem w494803 : w136858 := by
  intro g M hM hd
  have hL : w493923 g ∣ M := (dvd_mul_right _ _).trans hd
  have h₄ : 4 ∣ M := (Dvd.dvd.mul_right (pow_dvd_pow 2 (show 2 ≤ g + 4 by omega)) _).trans hL
  obtain ⟨δ, hδ⟩ := w981283 hM (Nat.le_of_dvd hM hL) h₄
  refine ⟨w872784 hM.ne' hd, fun τ h L _ _ i y hy hζ _ F _ _ ρ hρ s τ' σ ε h' hε ker k ⟨c, hc⟩ => ?_⟩
  exact w019208 hM h hρ (w872784 hM.ne' hd τ h L i y hy hζ).1 (w707701 hM
    (even_iff_two_dvd.2 (.trans (by decide) h₄)) (hδ τ h L i y hy F ρ hρ) h' hε ker hc)

end w595962
