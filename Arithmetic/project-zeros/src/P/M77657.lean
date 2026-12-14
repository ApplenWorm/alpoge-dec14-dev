module

public import P.M44762
public import P.M80661
import P.M01645
import P.M90789
import P.M99325
import P.M89384

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v795985
open w357961 w357961.w080701 w357961.w560388 w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w273130 (hW : w883580.w356041) {b : σ → ℕ → ℝ → ℝ≥0} (hb : ∀ α, w883580.w849085 n (b α))
    {K : ℝ≥0} (w791419 : ∀ α i, ∀ μ ∈ v383305 p, b α i μ ≤ K) {h : (w131897 → σ → ZMod (p ^ n)) → W.M.F} (hh : Eqv h)
    {δ : ℝ} (hδ : 0 ≤ δ) (hl₁ : w838105 δ (w883580.Cone.v896483 S n b) h) (hl₂ : w838105 δ h fun E => K • w851296 W E)
    (h₀ : ∀ E : w131897 → σ → ZMod (p ^ n), w369767 E → w225675 (w962033 (h E)) ≤ δ)
    {E : w131897 → σ → ZMod (p ^ n)} (hE : w369767 E) :
    dist (w883580.Cone.v896483 S n b E) (h E) ^ 2 ≤
      K * (w530770 (h E) (w851296 W E) - w530770 (w883580.Cone.v896483 S n b E) (w851296 W E)) +
        10 * δ * (K * w225675 (w851296 W E) + w225675 (h E) + w225675 (w883580.Cone.v896483 S n b E) + δ) := by
  have hfix : v050344 E (h E) := fun g hg => by rw [hh g E hE, hg]
  have w285542 : w225675 (w883580.Cone.v896483 S n b E) ^ 2 - δ * w225675 (w883580.Cone.v896483 S n b E) ≤
      w530770 (w883580.Cone.v896483 S n b E) (h E) :=
    w504155 (w883580.Cone.w339247 S hb) (w883580.Cone.w717079 S hb fun α μ hμ => w791419 α 0 μ hμ) hE.1
      (f := id) hE hfix ((w405072.mp hl₁) E hE)
  have hUp := v411299.w849300 S hW hb w791419 hh hδ hl₁ hl₂ h₀ hE
  have h1 := w603083 (w883580.Cone.v896483 S n b E)
  have h2 := w603083 (h E)
  have h3 := w603083 (w851296 W E)
  have hK : (0 : ℝ) ≤ K := K.2
  rw [w903466.v758105]
  nlinarith [mul_nonneg hδ h1, mul_nonneg hδ h2, mul_nonneg hδ (mul_nonneg hK h3), mul_nonneg hδ hδ]

end w920300.v795985
