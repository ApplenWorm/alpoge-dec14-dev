module
public import Mathlib.Data.Real.Basic
public import Mathlib.Logic.Function.Iterate

@[expose] public section

noncomputable section
namespace w883580.w825613

def w742702 (γ : ℝ) (om : ℕ → ℝ) (i : ℕ) : ℝ := if i = 0 then om 0 + max γ 0 else om (i - 1)

def w321511 (γ e : ℝ) (om : ℕ → ℝ) (i : ℕ) : ℝ := max ((w742702 γ om i + om i) / 2 - e) 0

def w136937 (e : ℝ) (om : ℕ → ℝ) (i : ℕ) : ℝ := max ((om i + om (i + 1)) / 2 - e) 0

def v384309 (γ e : ℝ) (om : ℕ → ℝ) : ℕ → ℝ := fun i => (w321511 γ e om i + w136937 e om i) / 2

def v872073 (γ e : ℝ) (N : ℕ) : ℕ → ℝ := (v384309 γ e)^[N] 0

end w883580.w825613
