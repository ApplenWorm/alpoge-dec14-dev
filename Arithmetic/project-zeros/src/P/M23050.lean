module
public import P.M24467
public import P.M52190
public import P.M48366
public import P.M08298

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w523470.w405892

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080} {w779923 : w566519} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

structure v232698 (w : w883580.w178017) (sc : w816080) (w779923 : w566519) (q q' : ℕ) [NeZero q] [NeZero q']
    (p g g' top : ℕ → ℝ → ℝ≥0) (lam : ℝ≥0) : Prop where
  w084376 : lam ≤ 1
  w350050 : w648824.w841544 sc
  w654594 : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)
  w321324 : w883580.w849085 sc.n p ∧ w883580.w849085 sc.n g ∧ w883580.w849085 sc.n g' ∧ w883580.w849085 sc.n top
  tiles : w779923.w616240 p ∧ w779923.w616240 g ∧ w779923.w616240 g' ∧ w779923.w616240 top
  w340815 : ∀ j μ, g j μ = 0 ∨ g j μ = 1
  w718639 : ∀ j μ, g' j μ = 0 ∨ g' j μ = 1
  w247095 : ∀ j μ, top j μ = 0 ∨ top j μ = 1
  w131021 : ∀ j μ, g j μ ≤ g' j μ
  w614672 : ∀ j μ, p j μ ≤ lam
  w834791 : ∀ j μ, g' j μ ≠ 0 → p j μ = lam
  le_top : ∀ j μ, p j μ + (1 - lam) * g' j μ ≤ top j μ
  w746093 : ∀ (a : ℕ → ℝ → ℝ≥0), w883580.w849085 sc.n a → w779923.w616240 a → (∀ j μ, a j μ ≤ top j μ) →
      (∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.w514595 sc Q a)) ∧
      (∃ ζ : w551197 w sc q a, w648824.w464626 ζ) ∧ (∃ ζ : w551197 w sc q' a, w648824.w464626 ζ)
  qq : (q' : ℝ) * sc.T ^ 10 ≤ q
  w147868 : Real.log q ≤ sc.T ^ (1 / 2000 : ℝ)

end w920300.v193216.w523470.w405892
