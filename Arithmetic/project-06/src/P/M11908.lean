import P.M61969
import P.M35996

noncomputable section
namespace w439130.v262029.w945044
open w439130.w906888.w487073

namespace w182273

private theorem w689851 {G G' : ℕ → ℕ} (hL : w439130.V.w618655.Lift G G') (n : ℕ) : 20 * (n + 1) ≤ G' n := by
  have hG := hL.1
  have h₁ : n + 1 ≤ G^[2] n := hG.up (hG.w877084 1 n) (by norm_num)
  have h₂ : 20 ≤ G^[2] n := le_trans (by norm_num) (hG.w397981 n)
  exact hL.le (hG.v904578 h₂ h₁) (by norm_num)

end w182273

theorem w539422 : w182273 := by
  intro h hd hr G G' hL μ _ _
  refine ⟨20 * ((Fintype.card μ : ℝ) + 1), ?_, h hd hr μ⟩
  exact_mod_cast w182273.w689851 hL (Fintype.card μ)

end w439130.v262029.w945044
