module
public import P.M01398

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Function.Periodic
open scoped MatrixGroups ModularForm Manifold

noncomputable def w571712 (D : ℕ) : ℝ :=
  Real.sqrt (1 + (NumberField.hermiteTheorem.boundOfDiscBdd D : ℝ) ^ 2)

noncomputable def w021098 (d : ℕ) (S₀ B : ℝ) : ℕ :=
  (3 * ⌈1000 * d * S₀ ^ 2 + 2 * B⌉₊) ^ d

def w101740 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Finset ℕ) (S₀ : ℝ), (∀ l ∈ S, l.Prime) → 1 ≤ S₀ →
    ∑ l ∈ S, Real.log l ≤ S₀ →
    ∃ l : ℕ, l.Prime ∧ l ∉ S ∧
      l ≤ w021098 (finrank ℚ K)
        (S₀ + finrank ℚ K ^ 2 * Real.log (2 * w571712 (discr K).natAbs))
        (w571712 (discr K).natAbs) ∧
      ∃ q : Ideal (𝓞 K), q.IsMaximal ∧ (l : 𝓞 K) ∈ q ∧ Ideal.absNorm q = l

end w387988
