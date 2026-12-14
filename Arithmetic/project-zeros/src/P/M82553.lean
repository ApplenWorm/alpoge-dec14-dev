module

public import P.M44270
public import P.M05399

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w108736

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.w209100 w920300.Filter w920300.Filter.w052702

def w688599 (p : ℕ) [Fact p.Prime] (f g : (ZMod p)[X]) (e : Fin 3 → ℕ) (t : v617641) : Prop :=
  IsCoprime f g ∧ 1 ≤ w555703 f g ∧
    (∀ v, e v ≠ 0 → v482624 f g (v343061 p (v617641.v500975 p (v253188 v))) = v343061 p (v617641.v500975 p (v253188 v)) ∧
      e v ≤ w644355 f g (v343061 p (v617641.v500975 p (v253188 v)))) ∧
    v343061 (K := w702044 p) p (t.v500975 p) = v482624 f g (v343061 p (v617641.v500975 p (some 0)))

def w387158 (a : ℝ≥0) (k : ℕ) (𝒥 : Set ℝ) : ℝ → ℝ≥0 :=
  𝒥.indicator fun μ => min a ((k : ℝ) * μ).toNNReal

def w812868 (a : ℝ≥0) (k : ℕ) (𝒥 : Set ℝ) : ℝ → ℝ≥0 :=
  𝒥.indicator fun μ => a - ((k : ℝ) * μ).toNNReal

end w920300.Filter.w108736
