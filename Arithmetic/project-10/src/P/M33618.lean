module
public import P.M66928
public import P.M86726
public import P.M63382
public import P.M15763
public import P.M72165

@[expose] public section

namespace w387988

open w351061 Real

private theorem w636706 {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K)
    (h : w481361 ε K) : w716492 ε K :=
  w913522 ε K hε hε' hK w065003
    (w282376 ε K hε hε' hK (w751923 ε K h))

private theorem w103378 (W : WeierstrassCurve ℤ) :
    w019674 (W.map (Int.castRingHom ℂ)) = max (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2) := by
  simp only [w019674, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Int.coe_castRingHom,
    Complex.norm_intCast, sq_abs]

private theorem w944311 {ε K : ℝ} (hG : w716492 ε K)
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (w159613 : w588313 W) :
    w019674 (W.map (Int.castRingHom ℂ)) ≤
      6 ^ 12 * (K * (36 * (w445573 W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) := by
  refine le_trans ?_ (hG W hΔ w159613)
  rw [w103378]
  push_cast
  exact le_max_left _ _

private theorem w129798 {ε X : ℝ} (hε' : ε < 1 / 5) (hX : 0 ≤ X) :
    ((6 : ℝ) ^ 12 * X ^ (6 / (1 - 5 * ε))) ^ (1 / 12 : ℝ) =
      6 * X ^ (1 / (2 * (1 - 5 * ε))) := by
  have w713276 : (1 - 5 * ε) ≠ 0 := by linarith
  rw [mul_rpow (by positivity) (rpow_nonneg hX _), ← rpow_mul hX, ← rpow_natCast,
    ← rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
  congr 1
  · norm_num
  · congr 1
    field_simp
    ring

theorem w669953 : w961907 := by
  intro ε K hε hε' hK w083233 W hΔ w159613
  have hS := w944311 (w636706 hε hε' hK w083233) W hΔ w159613
  have hX : 0 ≤ K * (36 * (w445573 W : ℝ)) ^ (1 + ε) :=
    mul_nonneg (by linarith) (rpow_nonneg (by positivity) _)
  have hS0 : 0 ≤ w019674 (W.map (Int.castRingHom ℂ)) := by
    rw [w103378]
    positivity
  calc w019674 (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ)
      ≤ (6 ^ 12 * (K * (36 * (w445573 W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε))) ^
          (1 / 12 : ℝ) := rpow_le_rpow hS0 hS (by norm_num)
    _ = w707298 ε K (w445573 W) := by
      rw [w129798 hε' hX, w707298]

end w387988
