import Mathlib

namespace w217432

open Height
section Jacobian
variable {Ω : Type} [Field Ω]

def v050344 (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

end Jacobian

abbrev w340002 := AlgebraicClosure ℚ

abbrev w870640 := IntermediateField ℚ w340002

noncomputable abbrev v419327 (k : w870640) := v050344 (k : Set w340002)

def w963085 {p : ℕ} [Fact p.Prime] (e : w340002 →+* PadicAlgCl p) (q : ℕ) (g : RingAut w340002) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

def w788031 (m : ℕ) (g : RingAut w340002) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (e : w340002 →+* PadicAlgCl p), m < p ∧ w963085 e 1 g

def w876925 {k : w870640} (N : Subgroup (v419327 k)) : Prop :=
  ∃ S : Finset w340002, ∀ g : v419327 k, (∀ z ∈ S, g.1 z = z) → g ∈ N

end w217432
