module

public import P.M57832
public import P.M63347

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w357961.w560388
open w075803

structure v818032 (X : w213904) (R : w913560) extends v232698 R where
  exact : ∀ᶠ p in R.w113581, X p.2 (A.res p.2) R.n (ζ p) (w374330 p.1)
  normal : ∀ᶠ p in R.w113581, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod ((p.2 : ℕ) ^ R.n)) a,
    w369767 (fun ω α => E α ω) →
      (ζ p E a).v008408 = ProbabilityTheory.gaussianReal 0 (w903466.w225675 (ζ p E a) ^ 2).toNNReal

end w357961.w560388
