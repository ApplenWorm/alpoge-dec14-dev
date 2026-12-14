import P.M84837
import P.M49337

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466

namespace w968957

private theorem w112090 {L : Type*} [w694147 L] (u v : w560912 L) :
    u.w219048 ⊞₂ v.w219048 = (u ⊞₂ v).w219048 := by
  rw [w560912.w219048, w560912.w219048, w560912.w219048, w560912.w861523, w903466.w661912, w560912.w861523, w903466.w661912,
    w560912.w028171, w560912.w115079, neg_add_rev]

private theorem w074827 {A : v166225} (g : w354531) (y : A.M.F) :
    w903466.w225675 (y ⊞₂ g • y).w219048 ≤ 2 * w903466.w225675 y.w219048 := by
  have hg : dist (g • y).w219048 0 = dist y.w219048 0 := by
    change dist (A.tow058570.v481252 g y).w219048 0 = _
    rw [w560912.w219048, w560912.w219048, A.tow058570.w882102]
    change dist (A.tow058570.v481252 g (y.v933416 (-y.v463997))) 0 = _
    calc _ = dist (A.tow058570.v481252 g (y.v933416 (-y.v463997))) (A.tow058570.v481252 g 0) := by
          rw [A.tow058570.w396783]
      _ = _ := (A.tow058570.w342734 g).dist_eq _ _
  have hb := w903466.w933315 y.w219048 (g • y).w219048 0 0
  rw [w903466.w360789] at hb
  unfold w903466.w225675
  rw [← w112090]
  linarith

private theorem w908052 (δ : ℝ) (j : ℕ) :
    2 * (√2 * δ) / √2 ^ j = 2 * (2 * δ / √2 ^ (j + 1)) := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : √2 ≠ 0 := by positivity
  have hq : √2 ^ j ≠ 0 := by positivity
  have e : 2 * δ / (√2 ^ j * √2) = √2 * δ / √2 ^ j := by
    rw [div_eq_div_iff (by positivity) hq]
    linear_combination (-(δ * √2 ^ j)) * hs
  rw [pow_succ, e]
  ring

end w968957

open w968957 in
theorem w814921 : w521315 := by
  intro hT w886503 A n S I₀ I Φ j₀ h a₀ a₁ a' μ hI keep hΦ ha₀ ha₁ ha' hμ j
  have c0 : 0 ≤ S.c₀ := S.w727006.nonneg
  have w270603 : 0 ≤ S.w894435 := by unfold v501792.w894435; positivity
  have w112052 : 0 ≤ S.v159054 := Real.sqrt_nonneg _
  induction j with
  | zero =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨w971534, ly, w157196⟩ := hy
    simp only [pow_zero, one_mul] at hρ hD
    push_cast at hm
    have low : S.w135607 y := ⟨w971534, ly.mono hρ, by linarith⟩
    have w399197 := (w886503 S I₀ I y δ e m hI low hsym).2 (by linarith)
    have hε : 0 ≤ 2 * δ + 2 * e + S.v159054 := by linarith
    have hle := hΦ.le y _ low hε fun l => w399197 (h l) (keep l)
    have w456038 : a₁ * (2 * δ + 2 * e + S.v159054) ≤ a₁ * (2 * δ + 2 * (e + S.v159054)) :=
      mul_le_mul_of_nonneg_left (by linarith) ha₁
    simp only [pow_zero, div_one, Nat.cast_zero, zero_mul, add_zero]
    linarith
  | succ j ih =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨w971534, ly, w157196⟩ := hy
    have w109557 : 0 ≤ A.D y := A.w285291 w971534
    have w887066 : ρ ≤ S.w392597 := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have w337119 : 2 ^ j * (2 * ρ) ≤ S.w392597 := by rw [← mul_assoc, ← pow_succ]; exact hρ
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have w750152 : 2 ^ j * ((2 * D + S.w894435) + S.w894435) ≤ S.w806956 := by
      have e2 : (2 : ℝ) ^ j * ((2 * D + S.w894435) + S.w894435) = 2 ^ (j + 1) * (D + S.w894435) := by ring
      rw [e2]; exact hD
    have w866059 : D + S.w894435 ≤ S.w806956 := by nlinarith
    have low : S.w135607 y := ⟨w971534, ly.mono w887066, by linarith⟩
    obtain ⟨⟨g, hoff, w592570⟩, -⟩ := w886503 S I₀ I y δ e m hI low hsym
    have fg : A.w152852 (g • y) := w971534.v481252 g
    have w553964 : w904492.w327685 (g • y) ρ := w075803.w352097.w028290 ly g
    have Dg : A.D (g • y) = A.D y := A.w316874 g w971534
    have w152057 : S.w135607 (g • y) := ⟨fg, w553964.mono w887066, by rw [Dg]; exact low.2.2⟩
    obtain ⟨hDz, -⟩ := hT S y (g • y) low w152057
    have hb := hΦ.box y (g • y) low w152057
    have hi := hΦ.inv g y hoff low
    have w652651 : w904492.w327685 (y ⊞₂ g • y) (2 * ρ) := by rw [two_mul]; exact ly.box w553964
    have w094225 : A.D (y ⊞₂ g • y) ≤ 2 * D + S.w894435 := by linarith
    have w681963 : 0 ≤ 2 * e + S.v159054 := by linarith
    have w472162 : 0 ≤ √2 * δ := mul_nonneg (Real.sqrt_nonneg 2) hδ
    push_cast at hm ⊢
    have hm' : m + S.w456622 + ((j : ℝ) + 1) * S.w456622 < S.card := by linarith
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + S.w894435) (√2 * δ) (2 * e + S.v159054) (m + S.w456622)
      ⟨w971534.box fg, w652651, w094225⟩ w337119 w750152 w592570 w472162 w681963 hm'
    rw [w908052] at IH
    set q := 2 * δ / √2 ^ (j + 1)
    set Y := w903466.w225675 y.w219048
    have hY : 0 ≤ Y := w903466.w603083 _
    have hc : 0 ≤ a₀ + j * a' := add_nonneg ha₀ (mul_nonneg (Nat.cast_nonneg j) ha')
    have w456038 : (a₀ + j * a') * w903466.w225675 (y ⊞₂ g • y).w219048 ≤ (a₀ + j * a') * (2 * Y) :=
      mul_le_mul_of_nonneg_left (w074827 g y) hc
    have w475049 : 0 ≤ a' * Y := mul_nonneg ha' hY
    nlinarith

end w439130.w906888.w682013
