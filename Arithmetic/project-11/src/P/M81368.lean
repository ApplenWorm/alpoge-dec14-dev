import P.M87571
import P.M45441
import P.M78089
import P.M11882
import P.M19127

open scoped NNReal BigOperators
noncomputable section
namespace w403962.v288354
open w357961 w357961.w075803 w903466

theorem w027252 : w828994 := by
  intro _ _ _ S I y e m e' m' h he hm
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans hm, fun P hP w982678 => ?_⟩
  obtain ⟨Γ, E, w, hi, hf, hd⟩ := hq P hP w982678
  exact ⟨Γ, E, w, hi, hf, hd.trans he⟩

theorem w621397 (hR : w982958.w357733) : w336028 := by
  intro A d _ S I Φ a a' μ hΦ ha ha' hμ w275207 j
  have c0 : 0 ≤ S.w888671 := S.w872210.nonneg
  have w229224 : 0 ≤ S.w888671 * (S.w128037 : ℝ) ^ 2 := by positivity
  have w592256 : 0 ≤ S.w675907 := Real.sqrt_nonneg _
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hs1 : 1 ≤ √2 := Real.one_le_sqrt.mpr one_le_two
  have w447567 : √2 ≤ 3 / 2 := by nlinarith
  induction j with
  | zero =>
    intro y ρ D e m w971534 ly hD hρ w866059 _ _ _
    simp only [pow_zero, one_mul] at hρ w866059
    have h1 := hΦ.le y ⟨w971534, ly.mono hρ, by linarith⟩
    have h2 : 0 ≤ a' * w225675 y.w219048 := mul_nonneg ha' (w603083 _)
    simp only [pow_zero, div_one, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    linarith
  | succ j ih =>
    intro y ρ D e m w971534 ly hD hρ w866059 hsym he hm
    have hD0 := d.w285291 w971534
    have w887066 : ρ ≤ S.w128037 := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have w337119 : 2 ^ j * (2 * ρ) ≤ S.w128037 := by rwa [← mul_assoc, ← pow_succ]
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
    rw [pow_succ] at w866059
    push_cast at hm ⊢
    have hjl : 0 ≤ (j : ℝ) * S.w068945 := mul_nonneg (Nat.cast_nonneg j) w275207
    have w065424 : D + 2 * S.w888671 * (S.w128037 : ℝ) ^ 2 ≤ S.w710886 := by nlinarith
    have low : S.w623600 y := ⟨w971534, ly.mono w887066, by linarith⟩
    obtain ⟨g, hoff, hnorm, w592570⟩ := w656676 hR S I y e m low hsym he (by linarith)
    have fg : A.w152852 (g • y) := w971534.v481252 g
    have w553964 : w904492.w327685 (g • y) S.w128037 := w352097.w028290 (ly.mono w887066) g
    have Dg : d.D (g • y) = d.D y := d.w316874 g w971534
    have w152057 : S.w623600 (g • y) := ⟨fg, w553964, by rw [Dg]; exact low.2.2⟩
    have hb := hΦ.box y (g • y) low w152057
    have hi := hΦ.inv g y hoff low
    have w652651 : w904492.w327685 (y ⊞₂ g • y) (2 * ρ) := by
      rw [two_mul]; exact ly.box (w352097.w028290 ly g)
    have w046396 := w352097.w977116 d c0 S.w872210.box S.w366885 w971534 fg (ly.mono
        w887066) w553964
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + 2 * S.w888671 * (S.w128037 : ℝ) ^ 2) (2 *
        e + S.w675907)
      (m + S.w068945) (w971534.box fg) w652651 (by linarith) w337119 (by linarith) w592570 (by linarith)
      (by linarith)
    have hT : a / √2 ^ (j + 1) * √2 = a / √2 ^ j := by
      rw [pow_succ]; field_simp
    have w669565 : a / √2 ^ j ≤ a := div_le_self ha (one_le_pow₀ hs1)
    have w846707 : 0 ≤ a / √2 ^ j := by positivity
    set t := a / √2 ^ j
    set T := a / √2 ^ (j + 1)
    set s := √2
    set Y := w225675 y.w219048
    set Z := w225675 (y ⊞₂ g • y).w219048
    have hY : 0 ≤ Y := w603083 _
    have w791868 : 2 * T = t * s := by linear_combination s * hT - T * hsq
    have hc : 0 ≤ 4 * e + S.w675907 := by linarith
    have w475049 : (t + 2 * a') * Z ≤ (t + 2 * a') * (s * Y + (4 * e + S.w675907)) :=
      mul_le_mul_of_nonneg_left hnorm (by linarith)
    have w303567 : 2 * (T * Y) = t * (s * Y) := by linear_combination Y * w791868
    have w824431 : a' * (s * Y) ≤ a' * (3 / 2 * Y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w447567 hY) ha'
    have w353047 : t * (4 * e + S.w675907) ≤ a * (4 * e + S.w675907) :=
        mul_le_mul_of_nonneg_right w669565 hc
    have w670006 : 0 ≤ (j : ℝ) * (a + 2 * a') * (e + S.w675907) := by positivity
    nlinarith

end w403962.v288354
