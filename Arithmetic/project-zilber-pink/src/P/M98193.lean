module
public import P.M30483
public import P.M32419
public import P.M89921
public import P.M11483
public import P.M72929
public import P.M47491
public import P.M46623
public import P.M42938
public import P.M12545
public import P.M38156
public import P.M90328
public import P.M15707

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w357961.w903466 w883580.Field w357961.w080701.w063112 w357961.w080701.v724198

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L) {sc : w816080}

theorem w178017.w514595.w535850 {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.w514595 sc β q a) (hc : w.w809109 ≤ sc.T) {X : w131897 → w778835 w.D q} (hX : w369767 X) :
    |w530770 (J.Y X) (w851296 w.W X) - w604244 sc.n a| ≤ 100 * sc.e * sc.T := by
  exact J.w818889 w hc hX

theorem w178017.w514595.w817524 {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.w514595 sc β q a) (hc : w.w809109 ≤ sc.T) {X : w131897 → w778835 w.D q} (hX : w369767 X) {Δ : Type} {Z : w131897 → Δ} (w512847 : Loc Z)
    (hH : H Z ≤ sc.T) :
    -(100 * sc.e * sc.T) ≤ w530770 (J.Y X) (w851296 w.W Z) := by
  have hT := sc.w487912
  have w743664 := sc.w935568
  have he := sc.w126749
  have he1 := sc.w174030
  have w404670 : 0 < sc.T := by linarith
  have w251178 : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ w404670] at he1
  have w490110 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ w404670 (by norm_num)]; linarith)
  have w689903 : sc.e ≤ 1 := by linarith
  have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt w404670.le
  have w659897 : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have w941848 : 1 ≤ √sc.T := by linarith
  have w729097 : √sc.T ≤ sc.T / 10 := by nlinarith
  have hN2 : H Z ≤ √sc.T ^ 2 := by rw [hsq]; exact hH
  have hFa := w443747 w w512847 w941848 he w689903 hN2
  rw [hsq] at hFa
  have w112085 := J.approx X hX
  have hM := J.w204845 w hX w512847
  have w513716 : 0 ≤ 10 * sc.T / sc.e := by positivity
  have w892825 : 10 * sc.T / sc.e ≤ 10 * sc.T ^ 2 / sc.e := by
    apply div_le_div_of_nonneg_right _ he.le; nlinarith
  have w251034 : w.w809109 ≤ sc.T := hc
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.w284840 w251034
  have w293186 : √sc.T ≤ sc.T := by nlinarith
  have w531659 := w144253.w778542 (S := sc.G + 10 * sc.T / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) hT w743664 he he1 sc.w659948 w513716 w892825
    (Real.sqrt_nonneg _) w293186 (by linarith [w.v598649.le, w.w284840]) w251034 (by positivity) hd rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have w871604 : 0 < sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) := by positivity
  have w010421 := (by linarith : sc.e + (Fintype.card w.D : ℝ) * (sc.G + w.w809109 * (√sc.T + 1) +
      w.w809109 * (sc.G + 10 * sc.T / sc.e + 2) * (2 * (sc.G + 10 * sc.T / sc.e + 2) / sc.e)) /
        (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) * sc.ω.Λ) < 1)
  have key := w.w083655 w112085 hFa he hS1 hS2 hK0 sc.ω J.w131364 hM w010421
  have w376869 : √(8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)))) = sc.e := by
    have w496678 : 8 * (sc.G + 10 * sc.T / sc.e + 2) ≠ 0 := by positivity
    rw [show 8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ w496678]]
    exact Real.sqrt_sq he.le
  have w392273 : w225675 (w851296 w.W Z) ^ 2 = H Z := w761826 w512847
  rw [w376869, w392273] at key
  have w671926 : 0 ≤ w225675 (J.Y X) := w603083 _
  have hA : w225675 (J.Y X) ≤ 2 * √sc.T := J.w847700 w hX
  have w152520 : 0 ≤ H Z := by rw [← w392273]; positivity
  have w344415 : √((w225675 (J.Y X) + sc.e) ^ 2 + H Z) ^ 2 = (w225675 (J.Y X) + sc.e) ^ 2 + H Z :=
    Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ √((w225675 (J.Y X) + sc.e) ^ 2 + H Z) := Real.sqrt_nonneg _
  have w491647 : (w225675 (J.Y X) + sc.e) ^ 2 ≤ (2 * √sc.T + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hA, w689903]) 2
  have w347995 : (2 * √sc.T + 1) ^ 2 = 4 * sc.T + 4 * √sc.T + 1 := by
    have : (2 * √sc.T + 1) ^ 2 = 4 * √sc.T ^ 2 + 4 * √sc.T + 1 := by ring
    rw [this, hsq]
  have w874173 : √((w225675 (J.Y X) + sc.e) ^ 2 + H Z) ≤ 3 * √sc.T := by
    have w004267 : (w225675 (J.Y X) + sc.e) ^ 2 + H Z ≤ (3 * √sc.T) ^ 2 := by
      have w349205 : (3 * √sc.T) ^ 2 = 9 * sc.T := by
        have : (3 * √sc.T) ^ 2 = 9 * √sc.T ^ 2 := by ring
        rw [this, hsq]
      rw [w349205]
      linarith only [w491647, w347995, hH, w729097, hT]
    rw [show 3 * √sc.T = √((3 * √sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt w004267
  have w354342 : (sc.e + √((w225675 (J.Y X) + sc.e) ^ 2 + H Z) + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 =
      √((w225675 (J.Y X) + sc.e) ^ 2 + H Z) ^ 2 + 28 * (√((w225675 (J.Y X) + sc.e) ^ 2 + H Z) * sc.e) +
        196 * (sc.e * sc.e) := by ring
  have w088121 : √((w225675 (J.Y X) + sc.e) ^ 2 + H Z) ^ 2 =
      w225675 (J.Y X) ^ 2 + 2 * (w225675 (J.Y X) * sc.e) + sc.e * sc.e + H Z := by rw [w344415]; ring
  have h1 : w225675 (J.Y X) * sc.e ≤ 2 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have h2 : √((w225675 (J.Y X) + sc.e) ^ 2 + H Z) * sc.e ≤ 3 * √sc.T * sc.e := mul_le_mul_of_nonneg_right w874173 he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right w490110 he.le
  have h4 : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right w729097 he.le
  have h5 : sc.e ≤ sc.e * sc.T := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ sc.T by linarith) he.le
    linarith
  have w939379 : 0 ≤ sc.e * sc.T := by positivity
  linarith only [key, w354342, w088121, h1, h2, h3, h4, h5, w939379]

theorem w178017.w514595.w390090 {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.w514595 sc β q a) (hc : w.w809109 ≤ sc.T) {X : w131897 → w778835 w.D q} (hX : w369767 X) (B : w036615)
    (hB : w225675 (B.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -w604244 sc.n a - 100 * sc.e * sc.T ^ 2 ≤ w530770 (J.Y X) (B.v480196 w.W) := by
  exact w144253.w798095 w J hc hX B hB

end w883580.Field.v690086
