module
public import P.M21911

@[expose] public section

noncomputable section
namespace w920300.w185903.w331343
open w357961 w903466

variable {X : Type*} [MetricSpace X] [w903466 X]

theorem w605908 (x y : X) : w530770 x y = w530770 y x := by
  unfold w530770; rw [dist_comm]; ring

theorem w740247 {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : |a - b| ≤ δ) :
    |a ^ 2 - b ^ 2| ≤ δ * (2 * a + δ) := by
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) h
  have h1 : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  rw [h1, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
  have hb' : b ≤ a + δ := by linarith [(abs_le.mp h).1]
  calc |a - b| * (a + b) ≤ δ * (a + b) := mul_le_mul_of_nonneg_right h (add_nonneg ha hb)
    _ ≤ δ * (2 * a + δ) := mul_le_mul_of_nonneg_left (by linarith) hδ

theorem w062838 {x y y' : X} {δ : ℝ} (h : dist y y' ≤ δ) :
    w530770 x y - δ * (w225675 x + 2 * w225675 y + δ) ≤ w530770 x y' := by
  have hn : |w225675 y - w225675 y'| ≤ δ := by
    unfold w225675; exact le_trans (abs_dist_sub_le y y' 0) h
  have hd : |dist x y - dist x y'| ≤ δ := by
    rw [dist_comm x y, dist_comm x y']; exact le_trans (abs_dist_sub_le y y' x) h
  have hx : 0 ≤ w225675 x := dist_nonneg
  have hy : 0 ≤ w225675 y := dist_nonneg
  have h1 := w740247 hy (dist_nonneg : (0 : ℝ) ≤ dist y' 0) hn
  have h2 := w740247 (dist_nonneg : (0 : ℝ) ≤ dist x y) dist_nonneg hd
  have hxy : dist x y ≤ w225675 x + w225675 y := by
    unfold w225675; calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle _ _ _
      _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]
  have hδ : 0 ≤ δ := le_trans dist_nonneg h
  have h2' : |dist x y ^ 2 - dist x y' ^ 2| ≤ δ * (2 * (w225675 x + w225675 y) + δ) :=
    le_trans h2 (mul_le_mul_of_nonneg_left (by linarith) hδ)
  unfold w530770
  have e1 := (abs_le.mp h1).2
  have e2 := (abs_le.mp h2').1
  unfold w225675 at e1 e2 ⊢
  nlinarith [e1, e2]

theorem w981576 {x x' y : X} {δ : ℝ} (h : dist x x' ≤ δ) :
    w530770 x y - δ * (w225675 y + 2 * w225675 x + δ) ≤ w530770 x' y := by
  rw [w605908 x y, w605908 x' y]; exact w062838 h

theorem w468930 {Φ Φ' y y' : X} {δ₁ δ₂ G ε : ℝ} (h₁ : dist Φ' Φ ≤ δ₁) (h₂ : dist y' y ≤ δ₂)
    (h : G - ε ≤ w530770 Φ' y') :
    G - ε - δ₂ * (w225675 Φ' + 2 * w225675 y' + δ₂) - δ₁ * (w225675 y + 2 * w225675 Φ' + δ₁) ≤ w530770 Φ y := by
  have a := w062838 (x := Φ') h₂
  have b := w981576 (y := y) h₁
  linarith

end w920300.w185903.w331343

end
