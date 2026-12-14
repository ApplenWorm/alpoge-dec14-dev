module
public import P.M75473

@[expose] public section

noncomputable section

namespace w920300.v468098.w967668

theorem w234237 {ρ W D E a b S : ℝ} (hρ : 1 ≤ ρ) (hW : 0 ≤ W) (hDE : D ≤ E) (hE : 0 ≤ E) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hS : 0 ≤ S)
    (h : (ρ + 1) * (W + 1 + 1) * (W + 4) * E + (ρ + 1) * (W + 1 + 1) * (W + 4) * (a * b) ≤ S / 10 ^ 9) :
    (W + 1) * D + (W + 1) * a * b ≤ S ∧ (W + 1) * E + (W + 1) * a * b ≤ S / 10 ^ 9 ∧
      ρ * ((W + 1) * E + (W + 1) * a * b) + a * b + (W + 2) * a * b ≤ S / 10 ^ 9 := by
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have t1 : W + 1 + 1 ≤ (ρ + 1) * (W + 1 + 1) := le_mul_of_one_le_left (by linarith) (by linarith)
  have t2 : (ρ + 1) * (W + 1 + 1) ≤ (ρ + 1) * (W + 1 + 1) * (W + 4) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  have w823203 : (ρ + 1) * (W + 1 + 1) = ρ * (W + 1) + ρ + W + 2 := by ring
  have hP1 : W + 1 ≤ (ρ + 1) * (W + 1 + 1) * (W + 4) := by linarith
  have hP2 : ρ * (W + 1) + W + 3 ≤ (ρ + 1) * (W + 1 + 1) * (W + 4) := by linarith
  have e1 : (W + 1) * E ≤ (ρ + 1) * (W + 1 + 1) * (W + 4) * E := mul_le_mul_of_nonneg_right hP1 hE
  have e2 : (W + 1) * (a * b) ≤ (ρ + 1) * (W + 1 + 1) * (W + 4) * (a * b) := mul_le_mul_of_nonneg_right hP1 hab
  have w694113 : ρ * (W + 1) * E ≤ (ρ + 1) * (W + 1 + 1) * (W + 4) * E :=
    mul_le_mul_of_nonneg_right (by linarith) hE
  have w033666 : (ρ * (W + 1) + W + 3) * (a * b) ≤ (ρ + 1) * (W + 1 + 1) * (W + 4) * (a * b) :=
    mul_le_mul_of_nonneg_right hP2 hab
  have w574061 : (W + 1) * D ≤ (W + 1) * E := mul_le_mul_of_nonneg_left hDE (by linarith)
  have w024144 : S / 10 ^ 9 ≤ S := div_le_self hS (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have : (W + 1) * a * b = (W + 1) * (a * b) := by ring
    rw [this]; linarith
  · have : (W + 1) * a * b = (W + 1) * (a * b) := by ring
    rw [this]; linarith
  · have : ρ * ((W + 1) * E + (W + 1) * a * b) + a * b + (W + 2) * a * b =
        ρ * (W + 1) * E + (ρ * (W + 1) + W + 3) * (a * b) := by ring
    rw [this]; linarith

theorem w227126 {ρ W rr R δ σ ℓ S₂ : ℝ} (hρ : ρ = W + 2 * rr) (hr : 1 ≤ rr) (hW : 0 ≤ W) (hR : 0 ≤ R)
    (hδ1 : δ ≤ 1) (hσ : 1 ≤ σ) (hℓ : 0 ≤ ℓ)
    (hA : ρ * ((W + 1) * (R + 1)) + 1 + 20 * (ρ + 1) * σ * (1 + ℓ) + W + 2 + ρ + σ ≤ S₂) :
    (W + 1) * (R + 1) ≤ S₂ ∧ (W + 1) * (R + δ) ≤ S₂ ∧ ρ ≤ S₂ ∧ W + 2 * rr ≤ S₂ ∧ σ ≤ S₂ ∧
      ρ * ((W + 1) * (R + δ)) + δ + 20 * (W + 2 * rr + 1) * σ * (1 + ℓ) + W + 2 ≤ S₂ ∧ ρ⁻¹ ≤ S₂ := by
  have w653026 : 1 ≤ ρ := by rw [hρ]; linarith
  have h0 : 0 ≤ 20 * (ρ + 1) * σ * (1 + ℓ) := by positivity
  have hN : 0 ≤ (W + 1) * (R + 1) := by positivity
  have h1 : (W + 1) * (R + 1) ≤ ρ * ((W + 1) * (R + 1)) := le_mul_of_one_le_left hN w653026
  have h2 : (W + 1) * (R + δ) ≤ (W + 1) * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h3 : ρ * ((W + 1) * (R + δ)) ≤ ρ * ((W + 1) * (R + 1)) := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h4 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ w653026
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, ?_, by linarith⟩
  rw [← hρ]; linarith

theorem w159112 {W rr R δ σ ℓ s L w608293 : ℝ} (hW : 0 ≤ W) (hr : 1 ≤ rr) (hR : 0 ≤ R)
    (hδ1 : δ ≤ 1) (hσ1 : 1 ≤ σ) (hσ : σ ≤ s * (W + 1)) (w122429 : 0 ≤ ℓ) (hℓ : ℓ ≤ 2 * L) (hL : 1 ≤ L)
    (hs : 0 ≤ s) (w599816 : 200 * (R + 1 + s * L) * (W + 1) ≤ w608293) :
    (W + 2 * rr)⁻¹ * ((W + 2 * rr) * ((W + 1) * (R + δ)) + δ + 20 * (W + 2 * rr + 1) * σ * (1 + ℓ) + W + 2)
      + δ ≤ w608293 := by
  have hρ : 0 < W + 2 * rr := by linarith
  have w653026 : 1 ≤ W + 2 * rr := by linarith
  have key : (W + 2 * rr) * ((W + 1) * (R + δ)) + δ + 20 * (W + 2 * rr + 1) * σ * (1 + ℓ) + W + 2 ≤
      (W + 2 * rr) * (w608293 - δ) := by
    have a1 : (W + 1) * (R + δ) ≤ (W + 1) * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have a2 : σ * (1 + ℓ) ≤ (s * (W + 1)) * (3 * L) :=
      mul_le_mul hσ (by linarith) (by linarith) (by positivity)
    have a3 : 20 * (W + 2 * rr + 1) * σ * (1 + ℓ) ≤ 40 * (W + 2 * rr) * ((s * (W + 1)) * (3 * L)) := by
      have : 20 * (W + 2 * rr + 1) * σ * (1 + ℓ) = 20 * (W + 2 * rr + 1) * (σ * (1 + ℓ)) := by ring
      rw [this]
      have hpos : 0 ≤ σ * (1 + ℓ) := by positivity
      calc 20 * (W + 2 * rr + 1) * (σ * (1 + ℓ)) ≤ 40 * (W + 2 * rr) * (σ * (1 + ℓ)) :=
            mul_le_mul_of_nonneg_right (by linarith) hpos
        _ ≤ 40 * (W + 2 * rr) * ((s * (W + 1)) * (3 * L)) :=
            mul_le_mul_of_nonneg_left a2 (by linarith)
    have w560602 : (W + 2 * rr) * ((W + 1) * (R + δ)) ≤ (W + 2 * rr) * ((W + 1) * (R + 1)) :=
      mul_le_mul_of_nonneg_left a1 hρ.le
    have w531508 : (W + 2 * rr) * (200 * (R + 1 + s * L) * (W + 1) - δ) ≤ (W + 2 * rr) * (w608293 - δ) :=
      mul_le_mul_of_nonneg_left (by linarith) hρ.le
    have w142267 : 1 ≤ (W + 1) * (R + 1) := by nlinarith
    have a7 : (W + 2 * rr) * 1 ≤ (W + 2 * rr) * ((W + 1) * (R + 1)) := mul_le_mul_of_nonneg_left w142267 hρ.le
    have w955566 : (W + 2 * rr) * δ ≤ (W + 2 * rr) * 1 := mul_le_mul_of_nonneg_left hδ1 hρ.le
    have w595379 : 0 ≤ (W + 2 * rr) * (s * (W + 1) * L) := by positivity
    linarith
  have : (W + 2 * rr)⁻¹ * ((W + 2 * rr) * ((W + 1) * (R + δ)) + δ + 20 * (W + 2 * rr + 1) * σ * (1 + ℓ) + W + 2)
      ≤ w608293 - δ := by rw [inv_mul_le_iff₀ hρ]; exact key
  linarith

theorem w979987 {W rr o δ : ℝ} (hW : 0 ≤ W) (hr : 1 ≤ rr) (ho : 0 ≤ o) (hδ : 0 ≤ δ) :
    (W + 2 * rr)⁻¹ * ((W + 2 * rr) * (Real.sqrt (W + 1) * o + δ) + δ + (2 * (W + 2 * rr) + W + 3) * δ) + δ ≤
      200 * (Real.sqrt (W + 1) * (o + δ)) := by
  have hρ : 0 < W + 2 * rr := by linarith
  have hn : 1 ≤ Real.sqrt (W + 1) := by rw [Real.one_le_sqrt]; linarith
  have key : (W + 2 * rr) * (Real.sqrt (W + 1) * o + δ) + δ + (2 * (W + 2 * rr) + W + 3) * δ ≤
      (W + 2 * rr) * (200 * (Real.sqrt (W + 1) * (o + δ)) - δ) := by
    have w747348 : (W + 2 * rr) * δ ≤ (W + 2 * rr) * (Real.sqrt (W + 1) * δ) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hδ hn) hρ.le
    have w583709 : δ ≤ (W + 2 * rr) * δ := le_mul_of_one_le_left hδ (by linarith)
    have w462446 : (2 * (W + 2 * rr) + W + 3) * δ ≤ 6 * ((W + 2 * rr) * δ) := by nlinarith
    have w810668 : 0 ≤ (W + 2 * rr) * (Real.sqrt (W + 1) * o) := by positivity
    nlinarith
  have : (W + 2 * rr)⁻¹ * ((W + 2 * rr) * (Real.sqrt (W + 1) * o + δ) + δ + (2 * (W + 2 * rr) + W + 3) * δ)
      ≤ 200 * (Real.sqrt (W + 1) * (o + δ)) - δ := by rw [inv_mul_le_iff₀ hρ]; exact key
  linarith

theorem w010150 {ρ a b W L R T : ℝ} (hρ : 1 ≤ ρ) (hab : a ≤ b) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hR : 0 ≤ R) (hW : 0 ≤ W) (h : 200 * ρ * (R + 1 + b * L) * (W + 1) ≤ T) :
    200 * (R + 1 + a * L) * (W + 1) ≤ T := by
  have e1 : a * L ≤ b * L := mul_le_mul_of_nonneg_right hab hL
  have e2 : 0 ≤ a * L := mul_nonneg ha hL
  have w694113 : (R + 1 + a * L) * (W + 1) ≤ (R + 1 + b * L) * (W + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have w033666 : 0 ≤ (R + 1 + b * L) * (W + 1) := mul_nonneg (by linarith) (by linarith)
  have w574061 : (R + 1 + b * L) * (W + 1) ≤ ρ * ((R + 1 + b * L) * (W + 1)) := le_mul_of_one_le_left w033666 hρ
  linarith

end w920300.v468098.w967668
