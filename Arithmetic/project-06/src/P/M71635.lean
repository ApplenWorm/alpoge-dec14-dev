module
public import P.M19468

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

def w383697 (t : ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) := !![t, 0; 0, 1]

def w816173 (i : ℕ) : ℕ := i / 3 + 1

def w499150 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : ℕ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  X.det = (w816173 i : ZMod p) ∧
    (i % 3 = 0 ∧ X ≠ 0 ∧ w624301 X ψ = 0 ∨ i % 3 = 1 ∧ X ≠ 0 ∧ (∃ k : ZMod p, X = k • ψ) ∨
      i % 3 = 2 ∧ X = 0)

open Classical in
noncomputable def w753086 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : ℕ) : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ :=
  ∑ X ∈ Finset.univ.filter (w499150 ψ i), Finsupp.single (w816173 i, X) 1

noncomputable def w606159 (w090870 w320258 : ℕ → ℝ) (i : ℕ) : ℝ :=
  (if i % 3 = 1 then 0 else w090870 (w816173 i)) + (if i % 3 = 0 then 0 else w320258 (w816173 i))

open Classical in
noncomputable def w641840 (q : ℚ) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ :=
  ∑ X ∈ Finset.univ.filter (fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X.det = 0 ∧ w624301 X ψ = 0),
      Finsupp.single (0, X) 1 + q • Finsupp.single (0, 0) 1

noncomputable def w730290 (q : ℚ) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (n : ℕ) (w' : ℕ → ℚ) : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ :=
  w641840 q ψ + ∑ i ∈ Finset.range n, w' i • w753086 ψ i

end w387988
