module
public import P.M04309
public import P.M56035

@[expose] public section

noncomputable section
namespace w439130.v447140
open MvPolynomial

def w742595 (d : ℕ) (f : Polynomial ℤ) : MvPolynomial (Fin 2) ℤ := w946152 d f * X 0 * X 1

def w750163 : Prop := ∀ D t : ℕ, w680457 (w591814 D t) D (2 + 2 / (3 * ((t : ℝ) + 1)))

def w659245 : Prop :=
  ∀ (d : ℕ) (f : Polynomial ℤ), f.natDegree = d → 2 ≤ d → Irreducible (f.map (Int.castRingHom ℚ)) →
    w000119 (d + 2) (w742595 d f) ∧ w859874 (w742595 d f) = v804937 f

def w508174 : Prop :=
  ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) → ∀ m x y : ℤ, m ≠ 0 → x ≠ 0 → y ≠ 0 →
    w832505 S (m * x * y) ≤ Real.log |(m : ℝ)| + Real.log |(x : ℝ)| + Real.log |(y : ℝ)| +
        Real.log (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) ∧
      1 / (|(x : ℝ)| * |(y : ℝ)|) ≤ ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)

end w439130.v447140
