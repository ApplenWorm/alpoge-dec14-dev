module
public import P.M66674
public import Mathlib.Computability.Ackermann

@[expose] public section

noncomputable section

namespace w439130.w611278.w960567

open NumberField Module

theorem w318759 {C C' : ℕ → ℕ → ℕ → ℕ} (h : w348852 C)
    (hC : ∀ g n d, C g n d ≤ C' g n d) : w348852 C' := by
  intro g n d K _ A hd hg w920755 S hS m hm
  refine (h g n d K A hd hg w920755 S hS m hm).trans (EReal.coe_le_coe_iff.mpr ?_)
  have : (C g n d : ℝ) ≤ C' g n d := by exact_mod_cast hC g n d
  linarith

def w945811 (r x : ℕ) : ℕ := ack r (x + 5)

def w920003 : Prop :=
  ∀ (r : ℕ) (M₁ : ℕ → ℕ → ℕ) (C₁ : ℕ → ℕ → ℕ → ℕ → ℕ) (L₁ L₂ R : ℕ → ℕ) (N δ : ℕ → ℕ → ℕ)
    (b : ℕ → ℕ → ℝ), r ≤ 26 → (∀ g n, M₁ g n ≤ w945811 r (g + n)) →
    (∀ g n M d, C₁ g n M d ≤ w945811 r (g + n + M + d)) → (∀ g, L₁ g ≤ w945811 r g) →
    (∀ g, L₂ g ≤ w945811 r g) → (∀ g, R g ≤ w945811 r g) →
    (∀ g M, N g M ≤ w945811 r (g + M)) → (∀ g M, δ g M ≤ w945811 r (g + M)) →
    (∀ g M, 1 ≤ b g M * w945811 r (g + M)) → ∀ g n d,
      w283176 (fun g n => M₁ g n * ((L₁ g * L₂ g * R g) * (L₁ g * L₂ g * R g)))
        (fun g n M d => C₁ g n M d + ⌈w573305 N δ b g M d⌉₊) w800876
        w945773 g n d ≤ ack 40 (g + n + d + 5)

theorem w389688 (hA : w920003) {r : ℕ} {M₁ : ℕ → ℕ → ℕ}
    {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L₁ L₂ R : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (hθ : w316655 M₁ C₁) (hP : w408296 L₁ N) (hT : w366477 L₂ δ b)
    (hR : ∀ g, 0 < R g) (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → w073470 g M hM)
    (hD : w279537) (hb : w548258) (hgen : w799726)
    (w167755 : w605719) (hr : r ≤ 26) (w968127 : ∀ g n, M₁ g n ≤ w945811 r (g + n))
    (w083373 : ∀ g n M d, C₁ g n M d ≤ w945811 r (g + n + M + d))
    (w564663 : ∀ g, L₁ g ≤ w945811 r g) (w763603 : ∀ g, L₂ g ≤ w945811 r g)
    (w595790 : ∀ g, R g ≤ w945811 r g) (bN : ∀ g M, N g M ≤ w945811 r (g + M))
    (w365524 : ∀ g M, δ g M ≤ w945811 r (g + M)) (w128421 : ∀ g M, 1 ≤ b g M * w945811 r (g + M)) :
    w348852 fun g n d => ack 40 (g + n + d + 5) :=
  w318759 (w001592 hθ hP hT hR hC hD hb hgen w167755)
    (hA r M₁ C₁ L₁ L₂ R N δ b hr w968127 w083373 w564663 w763603 w595790 bN w365524 w128421)

end w439130.w611278.w960567
