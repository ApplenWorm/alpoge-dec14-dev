module
public import Q.M38184
public import Q.M15940
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

namespace w552359
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y ι : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype ι] [Inhabited V] {φ : w662671 K V → ℝ} {u v w : V}

lemma w689352 {p : Prop} (h : ¬ p) : (v777704 p : K) = 0 := by
  simp [v777704, h]

variable [DecidableEq ι]

end w552359
