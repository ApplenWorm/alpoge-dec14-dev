module

public import P.M82827

@[expose] public section

noncomputable section
namespace w357961.v174784
variable {V : Type} [Fintype V]

def w295566 (θ : ℝ) (p : v297605) : ℝ := p 0 * Real.cos θ + p 1 * Real.sin θ

def v928440 (K : Set v297605) (θ : ℝ) : ℝ := sSup (w295566 θ '' K)

def w772680 (K : Set v297605) : ℝ := (∫ θ in (0 : ℝ)..2 * Real.pi, v928440 K θ) / 2

def w528716 (y : V → v297605) : ℝ := (∫ θ in (0 : ℝ)..Real.pi, v928440 (Set.range y) θ) / 2

def w292643 (y : V → v297605) : ℝ := (∫ θ in Real.pi..2 * Real.pi, v928440 (Set.range y) θ) / 2

end w357961.v174784
