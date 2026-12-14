module
public import P.M91011

@[expose] public section

namespace w351061.Pair

open MvPolynomial

variable (P : Pair)

def v108557 (g : MvPolynomial (Fin (P.M + 1)) ℚ) : Subalgebra ℚ P.K :=
  Algebra.adjoin ℚ (insert (aeval P.x g)⁻¹ (Set.range P.x))

theorem w235517 (g : MvPolynomial (Fin (P.M + 1)) ℚ) (i : Fin (P.M + 1)) : P.x i ∈ P.v108557 g :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

theorem w389097 (g : MvPolynomial (Fin (P.M + 1)) ℚ) : (aeval P.x g)⁻¹ ∈ P.v108557 g :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

theorem w044056 (g : MvPolynomial (Fin (P.M + 1)) ℚ) : (P.v108557 g).FG := by
  classical
  refine ⟨insert (aeval P.x g)⁻¹ (Finset.univ.image P.x), ?_⟩
  simp [v108557]

def w743066.w707432 {N : ℕ} {f : Fin N → P.K} (g : MvPolynomial (Fin (P.M + 1)) ℚ)
    (hf : ∀ i, f i ∈ P.v108557 g) : P.w743066 f where
  A := P.v108557 g
  fg := P.w044056 g
  w548865 := P.w235517 g
  w339672 := hf

end w351061.Pair
