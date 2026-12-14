import P.M04874
import P.M13694
import P.M85613
import P.M02597

namespace w439130.v850939.w270966

open w351061 w387988 w387988.w593100 w387988.w875162 w439130.v262029.v131027 NumberField Module Real

theorem w776687 : w482588 :=
  w526205 w352910 w924095 w580289 w935893
    w526578 w712542

theorem w115672 : w731494 :=
  w984366 w612270 w688770 w937973 w532868

theorem w122273 (d : ℕ) : w588642 d (1 / 50) (w387805 d 49) := by
  have h := w167905 d 49
  norm_num at h ⊢
  exact h

theorem w632789 (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (hΔ : W.Δ ≠ 0) (w624850 : w182528 W) (hp : p.Prime) (hN : w158996 W p) (c γ d : ℕ) (A : ℝ)
    (hγ : γ = 120) (hc : c = 10 ^ 700) (hd : finrank ℚ F = d)
    (hA : A = w387805 d 49) :
    (p : ℝ) ≤ w336002 + 2 * d + 1 + (c * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
      c * (2 * (d + 50 * |A| * (1 + log |(discr F : ℝ)|))) ^ γ :=
  w933886.2.2 c γ d A (hc ▸ hγ ▸ w776687.2) (hA ▸ w122273 d) F hd W p hΔ w624850 hp hN

end w439130.v850939.w270966
