module
public import P.M30483
public import P.M32419
public import P.M89921
public import P.M11483
public import P.M72929
public import P.M42938
public import P.M12545
public import P.M38156
import P.M03106

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086.w144253
open w357961 w357961.w080701 w357961.w903466 w883580.Field w357961.w080701.w063112 w357961.w080701.v724198

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem w798095 (w : w178017 L) {sc : w816080} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.w514595 sc β q a) (hc : w.w809109 ≤ sc.T) {X : w131897 → w778835 w.D q} (hX : w369767 X) (B : w036615)
    (hB : w225675 (B.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -w604244 sc.n a - 100 * sc.e * sc.T ^ 2 ≤ w530770 (J.Y X) (B.v480196 w.W) := by
  have hT := sc.w487912
  have w743664 := sc.w935568
  have he := sc.w126749
  have he1 := sc.w174030
  have w404670 : 0 < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w251178 : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ w404670] at he1
  have w490110 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ w404670 (by norm_num)]; linarith)
  have w689903 : sc.e ≤ 1 := by linarith
  have hnn : w225675 (B.v480196 w.W) = w225675 (B.top w.W) :=
    (w098175 (w036615.w224517 (W := w.W) B)).1
  have hN : w225675 (B.v480196 w.W) ≤ sc.T := by
    rw [hnn]
    have h0 := w603083 (B.top w.W)
    nlinarith
  have w595136 : 0 ≤ w225675 (B.v480196 w.W) := w603083 _
  have hFa := w504969 w B w857782 he w689903 hN
  have w112085 := J.approx X hX
  have hM := J.w810628 w hX B
  have w513716 : 0 ≤ 10 * sc.T ^ 2 / sc.e := by positivity
  have w251034 : w.w809109 ≤ sc.T := hc
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.w284840 w251034
  have w531659 := w144253.w778542 (S := sc.G + 10 * sc.T ^ 2 / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) hT w743664 he he1 sc.w659948 w513716 le_rfl
    w404670.le le_rfl (by linarith [w.v598649.le, w.w284840]) w251034 (by positivity) hd rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T ^ 2 / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have w871604 : 0 < sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) := div_pos (pow_pos he 2) (by linarith)
  have w010421 := (by linarith : sc.e + (Fintype.card w.D : ℝ) * (sc.G + w.w809109 * (sc.T + 1) +
      w.w809109 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (2 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) / sc.e)) /
        (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) * sc.ω.Λ) < 1)
  have key := w.w083655 w112085 hFa he hS1 hS2 hK0 sc.ω J.w131364 hM w010421
  have w376869 : √(8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)))) =
      sc.e := by
    have w496678 : 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) ≠ 0 := by linarith
    rw [show 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) =
      sc.e ^ 2 by rw [← mul_div_assoc, mul_div_cancel_left₀ _ w496678]]
    exact Real.sqrt_sq he.le
  rw [w376869] at key
  have w646646 : 0 ≤ w604244 sc.n a := by
    unfold w604244
    refine Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
  have w671926 : 0 ≤ w225675 (J.Y X) := w603083 _
  have hA : w225675 (J.Y X) ≤ 2 * √sc.T := J.w847700 w hX
  have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt w404670.le
  have w659897 : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have w729097 : √sc.T ≤ sc.T / 10 := by nlinarith
  have w625586 : w604244 sc.n a ≤ 2 * sc.T + 100 := by
    have habs := J.w818889 w hc hX
    have w674471 : H X ≤ sc.T := by
      have h1 : H X ≤ Real.log (Fintype.card (w778835 w.D q)) := w883580.w340130 hX.1
      rw [w.w024311, Nat.cast_pow, Real.log_pow] at h1
      exact h1.trans J.w221366
    have w484146 : w225675 (w851296 w.W X) ^ 2 = H X := w761826 hX.1
    have w035044 : w225675 (w851296 w.W X) ≤ √sc.T := by
      apply Real.le_sqrt_of_sq_le; linarith
    have hip : w530770 (J.Y X) (w851296 w.W X) ≤ 2 * sc.T := by
      have hcs := le_abs_self (w530770 (J.Y X) (w851296 w.W X))
      have hcs' := w248048 (J.Y X) (w851296 w.W X)
      have w728137 : w225675 (J.Y X) * w225675 (w851296 w.W X) ≤ 2 * √sc.T * √sc.T :=
        mul_le_mul hA w035044 (w603083 _) (by positivity)
      have : 2 * √sc.T * √sc.T = 2 * sc.T := by rw [mul_assoc, ← sq, hsq]
      linarith
    have w715732 : 100 * sc.e * sc.T ≤ 100 := by linarith
    have := (abs_le.mp habs).1
    linarith
  set s := √((w225675 (J.Y X) + sc.e) ^ 2 + w225675 (B.v480196 w.W) ^ 2 + 2 * w604244 sc.n a) with w333378
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have w344415 : s ^ 2 = (w225675 (J.Y X) + sc.e) ^ 2 + w225675 (B.v480196 w.W) ^ 2 + 2 * w604244 sc.n a :=
    Real.sq_sqrt (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith [w646646]))
  have w874173 : s ≤ 2 * sc.T := by
    have w491647 : (w225675 (J.Y X) + sc.e) ^ 2 ≤ (2 * √sc.T + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hA, w689903]) 2
    have w347995 : (2 * √sc.T + 1) ^ 2 = 4 * sc.T + 4 * √sc.T + 1 := by
      have : (2 * √sc.T + 1) ^ 2 = 4 * √sc.T ^ 2 + 4 * √sc.T + 1 := by ring
      rw [this, hsq]
    have hN2 : w225675 (B.v480196 w.W) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ w595136 hN 2
    have w004267 : (w225675 (J.Y X) + sc.e) ^ 2 + w225675 (B.v480196 w.W) ^ 2 + 2 * w604244 sc.n a ≤
        (2 * sc.T) ^ 2 := by
      have w414016 : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith
      nlinarith [w491647, w347995, hN2, w625586, w729097]
    rw [w333378, show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt w004267
  have w354342 : (sc.e + s + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 = s ^ 2 + 28 * (s * sc.e) + 196 * (sc.e * sc.e) := by
    ring
  have w088121 : s ^ 2 = w225675 (J.Y X) ^ 2 + 2 * (w225675 (J.Y X) * sc.e) + sc.e * sc.e +
      w225675 (B.v480196 w.W) ^ 2 + 2 * w604244 sc.n a := by rw [w344415]; ring
  have h1 : w225675 (J.Y X) * sc.e ≤ 2 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have h2 : s * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right w874173 he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right w490110 he.le
  have h4 : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right w729097 he.le
  have h5 : sc.e * sc.T ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show sc.T ≤ sc.T ^ 2 by
      have := mul_le_mul_of_nonneg_left w857782 w404670.le; linarith) he.le
    linarith
  have w911673 : sc.e ≤ sc.e * sc.T := by
    have := mul_le_mul_of_nonneg_left w857782 he.le
    linarith
  have w939379 : 0 ≤ sc.e * sc.T := by positivity
  have e1 : 2 * sc.T * sc.e = 2 * (sc.e * sc.T) := by ring
  have e2 : sc.T / 10 * sc.e = (sc.e * sc.T) / 10 := by ring
  linarith only [key, w354342, w088121, h1, h2, h3, h4, h5, w911673, w939379, e1, e2]


end w883580.Field.v690086.w144253
