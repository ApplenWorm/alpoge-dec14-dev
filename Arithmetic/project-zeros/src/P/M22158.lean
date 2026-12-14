module

public import P.M09698
public import P.M68843

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w820556

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

def w019855 (g : w566519) (i₀ kl w202795 : ℕ) : Set ℝ := ⋃ i ∈ Finset.Ico (i₀ - kl) (i₀ + w202795), g.w158275 i

variable {w : w883580.w178017}

def w453656 {sc : w816080} {g : w566519} {i₀ kl w202795 κ m : ℕ} {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)]
    (w961230 : ∀ i, w.w514595 sc (Q' i) (Cone.w398937 m ((w019855 g i₀ kl w202795).indicator 1))) (ϖ : ℝ≥0) (R' : ℕ) :
    w889322 w (w231710 (κ := κ) Q') :=
  v477383.w145985 (5 * m) (w966174 ϖ R' (w117314 (κ := κ) w961230))

end w920300.Filter.w820556
