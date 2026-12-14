module
public import P.M90789

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w329844
open w357961 w357961.w080701 w357961.w560388 w903466 v767560

theorem w650086 {n n' : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (h : n ≤ n') : w849085 n' a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm => ha.2.2.2 m (h.trans hm)⟩

theorem w173743 (x y : ℝ≥0) :
    ((x : ℝ) - ((min x ((x + y) / 2) : ℝ≥0) : ℝ)) ^ 2 = ((x - y : ℝ≥0) : ℝ) ^ 2 / 4 := by
  rw [NNReal.coe_min, NNReal.coe_sub_def]
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
  rcases le_total (x : ℝ) y with h | h
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    ring

theorem w545253 (x y : ℝ≥0) :
    ((y : ℝ) - ((max y ((x + y) / 2) : ℝ≥0) : ℝ)) ^ 2 = ((x - y : ℝ≥0) : ℝ) ^ 2 / 4 := by
  rw [NNReal.coe_max, NNReal.coe_sub_def]
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
  rcases le_total (x : ℝ) y with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring

theorem w038376 {X : Type*} [MetricSpace X] [v767560 X] {x x' z : X} {g : ℝ} (h₁ : dist x z ^ 2 = g / 2)
    (h₂ : dist x' z ^ 2 = g / 2) (h₃ : 2 * g ≤ dist x x' ^ 2) : mid x x' = z := by
  have w621878 := w773463 x x' z (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [dist_comm z x, dist_comm z x', h₁, h₂] at w621878
  have hsq : dist z (w281695 x x' (1 / 2)) ^ 2 ≤ 0 := by nlinarith
  have h0 : dist z (w281695 x x' (1 / 2)) = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hsq (sq_nonneg _))
  exact (dist_eq_zero.1 h0).symm

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}

theorem w904140 {a a' c c' : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (ha' : w849085 n a') (hc : w849085 n c)
    (hc' : w849085 n c') {E₁ E₂ : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂)) :
    dist (w255659 S n a E₁ ⊞₂ w255659 S n c E₂) (w255659 S n a' E₁ ⊞₂ w255659 S n c' E₂) ^ 2 =
      w521941 p n a a' + w521941 p n c c' := by
  have h₁ : w369767 E₁ := hE.v206528
  have h₂ : w369767 E₂ := hE.snd
  have f₁ := S.w152097 (n := n) h₁
  have f₂ := S.w152097 (n := n) h₂
  have m₁ := w616143 S (E := E₁) ha
  have m₁' := w616143 S (E := E₁) ha'
  have m₂ := w616143 S (E := E₂) hc
  have m₂' := w616143 S (E := E₂) hc'
  obtain ⟨d, -, -⟩ := w986775 (w369767.v255836 hE) (f₁.2 _ m₁).1 (f₁.2 _ m₁').1 (f₁.2 _ (f₁.1.box _ m₁ _ m₁')).1
    (f₁.2 _ m₁).2 (f₁.2 _ m₁').2 (f₂.2 _ m₂).2 (f₂.2 _ m₂').2
  rw [d, w589569 S ha ha' h₁, w589569 S hc hc' h₂]

end w883580.Cone.w329844
