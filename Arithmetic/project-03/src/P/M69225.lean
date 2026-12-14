module
public import P.M73202

@[expose] public section

noncomputable section
namespace w439130.w642147.Frame.v349236
open Polynomial w439130.w642147.Frame

variable {F : Type} [Field F]

def w243700 (f : F[X]) (t : F) : F := resultant (w001743 f t) (derivative (w001743 f t))

def w707420 (w : AbsoluteValue F ℝ) (g : F[X]) : ℝ := ⨆ i, w (w147410 g i)

def w264825 (N M : ℕ) : ℝ := 1 / ((N : ℝ) * ((M : ℝ) - 1) * ((M : ℝ) - 2))

def w558345 (N : ℕ) (w : AbsoluteValue F ℝ) (f : F[X]) (t y : F) (i : ℕ) : ℝ :=
  Real.log (w (w541756 N f t y i)) - w264825 N f.natDegree * Real.log (w (w243700 f t)) -
    v739766 N f.natDegree / (f.natDegree.factorial : ℝ) * Real.log (w707420 w (w001743 f t))

def w127933 (N : ℕ) (w : AbsoluteValue F ℝ) (f : F[X]) : Prop :=
  (∀ i, w (f.coeff i) ≤ 1) ∧ w (resultant f (derivative f)) = 1 ∧ w ((N * f.natDegree.factorial : ℕ) : F) = 1

end w439130.w642147.Frame.v349236
