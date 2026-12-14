import P.M64945
import P.M45441
import P.M78089
import P.M11882
import P.M19127

open scoped NNReal BigOperators
namespace w439130.E.v234420.w727035.Top
open w439130.E w439130.E.v208099 w439130.E.v234420 w357961 w357961.w075803 w903466

theorem w066043 : w838295 := by
  intro _ _ A d n S I y e m e' m' h he hm
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans hm, fun P hP w982678 => ?_⟩
  obtain ⟨Γ, E, w, hi, hf, hd⟩ := hq P hP w982678
  exact ⟨Γ, E, w, hi, hf, hd.trans he⟩

theorem w484440 : w981821 := by
  intro _ _ _ w886503 A d n S I Φ a a' μ hΦ ha ha' hμ w275207 j
  have c0 : 0 ≤ S.c₀ := S.hA.nonneg
  have w229224 : 0 ≤ S.c₀ * (S.w392597 : ℝ) ^ 2 := mul_nonneg c0 (sq_nonneg _)
  have w592256 : 0 ≤ S.v159054 := Real.sqrt_nonneg _
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs1 : 1 ≤ Real.sqrt 2 := by nlinarith
  have w447567 : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
  induction j with
  | zero =>
    intro y ρ D e m w971534 ly hD hρ w866059 _ _ _
    have hD0 := d.w285291 w971534
    simp only [pow_zero, one_mul] at hρ w866059
    have low : S.w135607 y := ⟨w971534, ly.mono hρ, by linarith⟩
    have h1 := hΦ.le y low
    have hY := w603083 y.w219048
    have h2 : 0 ≤ a' * w225675 y.w219048 := mul_nonneg ha' hY
    simp only [pow_zero, div_one, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    nlinarith
  | succ j ih =>
    intro y ρ D e m w971534 ly hD hρ w866059 hsym he hm
    have hD0 := d.w285291 w971534
    have w887066 : ρ ≤ S.w392597 := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have w337119 : 2 ^ j * (2 * ρ) ≤ S.w392597 := by rw [← mul_assoc, ← pow_succ]; exact hρ
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    rw [pow_succ] at w866059
    push_cast at hm ⊢
    have hjl : 0 ≤ (j : ℝ) * S.w456622 := mul_nonneg (Nat.cast_nonneg j) w275207
    have w065424 : D + 2 * S.c₀ * (S.w392597 : ℝ) ^ 2 ≤ S.w806956 := by nlinarith
    have low : S.w135607 y := ⟨w971534, ly.mono w887066, by linarith⟩
    have w654594 : m + 2 * S.w456622 < S.W.card := by linarith
    obtain ⟨g, hoff, hnorm, w592570⟩ := w886503 S I y e m low hsym he w654594
    have fg : A.w152852 (g • y) := w971534.v481252 g
    have w553964 : w904492.w327685 (g • y) S.w392597 := w352097.w028290 (ly.mono w887066) g
    have w112488 : w904492.w327685 (g • y) ρ := w352097.w028290 ly g
    have Dg : d.D (g • y) = d.D y := d.w316874 g w971534
    have w152057 : S.w135607 (g • y) := ⟨fg, w553964, by rw [Dg]; exact low.2.2⟩
    have hb := hΦ.box y (g • y) low w152057
    have hi := hΦ.inv g y hoff low
    have w001209 : A.w152852 (y ⊞₂ g • y) := w971534.box fg
    have w652651 : w904492.w327685 (y ⊞₂ g • y) (2 * ρ) := by rw [two_mul]; exact ly.box w112488
    have w046396 := w352097.w977116 d c0 S.hA.box S.one_le w971534 fg (ly.mono w887066) w553964
    have w094225 : d.D (y ⊞₂ g • y) ≤ 2 * D + 2 * S.c₀ * (S.w392597 : ℝ) ^ 2 := by linarith
    have w971541 : 2 ^ j * ((2 * D + 2 * S.c₀ * (S.w392597 : ℝ) ^ 2) + 2 * S.c₀ * (S.w392597 : ℝ) ^ 2) ≤
        S.w806956 := by linarith
    have w681963 : 0 ≤ 2 * e + S.v159054 := by linarith
    have w812146 : m + S.w456622 + 2 * (j : ℝ) * S.w456622 < S.W.card := by linarith
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + 2 * S.c₀ * (S.w392597 : ℝ) ^ 2) (2 * e + S.v159054)
        (m + S.w456622)
      w001209 w652651 w094225 w337119 w971541 w592570 w681963 w812146
    have w094685 : 1 ≤ Real.sqrt 2 ^ j := one_le_pow₀ hs1
    have w190203 : Real.sqrt 2 ^ j ≠ 0 := by positivity
    have hsne : Real.sqrt 2 ≠ 0 := by positivity
    have hT : a / Real.sqrt 2 ^ (j + 1) * Real.sqrt 2 = a / Real.sqrt 2 ^ j := by
      rw [pow_succ]; field_simp
    have w669565 : a / Real.sqrt 2 ^ j ≤ a := div_le_self ha w094685
    have w846707 : 0 ≤ a / Real.sqrt 2 ^ j := div_nonneg ha (by positivity)
    set t := a / Real.sqrt 2 ^ j with ht
    set T := a / Real.sqrt 2 ^ (j + 1) with w954161
    set s := Real.sqrt 2 with hs
    set Y := w225675 y.w219048 with w850221
    set Z := w225675 (y ⊞₂ g • y).w219048 with w508491
    have hY : 0 ≤ Y := w603083 _
    have w791868 : 2 * T = t * s := by linear_combination s * hT - T * hsq
    have hA : 0 ≤ t + 2 * a' := by linarith
    have hc : 0 ≤ 4 * e + S.v159054 := by linarith
    have w475049 : (t + 2 * a') * Z ≤ (t + 2 * a') * (s * Y + (4 * e + S.v159054)) :=
      mul_le_mul_of_nonneg_left hnorm hA
    have w303567 : 2 * (T * Y) = t * (s * Y) := by linear_combination Y * w791868
    have w824431 : a' * (s * Y) ≤ a' * (3 / 2 * Y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w447567 hY) ha'
    have w353047 : t * (4 * e + S.v159054) ≤ a * (4 * e + S.v159054) := mul_le_mul_of_nonneg_right w669565 hc
    have w629055 : 0 ≤ (a + 2 * a') * (4 * e + 7 * S.v159054) := mul_nonneg (by linarith) (by linarith)
    have w839076 : 0 ≤ a' * Y := mul_nonneg ha' hY
    have w670006 : 0 ≤ (j : ℝ) * (a + 2 * a') * (e + S.v159054) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (by linarith)) (by linarith)
    nlinarith

end w439130.E.v234420.w727035.Top
