import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Tactic.Ring

section

namespace w403962
open MvPolynomial

section Pow
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {S S' W Z : Submodule K A}

theorem w582573 (h : S ≤ W) (h' : S' ≤ W) (a b : ℕ) :
    (S ⊔ S') ^ (a + b) ≤ S ^ a * W ^ b ⊔ S' ^ b * W ^ a := by
  induction a generalizing b with
  | zero => simpa using le_sup_of_le_left (pow_le_pow_left' (sup_le h h') b)
  | succ a iha =>
    induction b with
    | zero => simpa using le_sup_of_le_right (pow_le_pow_left' (sup_le h h') (a + 1))
    | succ b ihb =>
      rw [← add_assoc, pow_succ', Submodule.sup_mul]
      refine sup_le ?_ ?_
      · grw [show a + 1 + b = a + (b + 1) by omega, iha, Submodule.mul_sup]
        exact sup_le_sup (le_of_eq (by ring)) ((mul_le_mul' h le_rfl).trans_eq (by ring))
      · grw [ihb, Submodule.mul_sup]
        exact sup_le_sup ((mul_le_mul' h' le_rfl).trans_eq (by ring)) (le_of_eq (by ring))

theorem w588314 {m : ℕ} {P : Fin m → A} (h : ∀ a, P a ∈ S) : ∏ a, P a ∈ S ^ m :=
  Submodule.pow_subset_pow (M := S) <| Set.mem_pow.2 ⟨fun a => ⟨P a, h a⟩, List.prod_ofFn⟩

theorem w170738 {m : ℕ} (h : ∀ P : Fin m → A, (∀ a, P a ∈ S) → ∏ a, P a ∈ Z) :
    S ^ m ≤ Z := by
  rw [Submodule.pow_eq_span_pow_set, Submodule.span_le]
  intro x hx
  obtain ⟨P, rfl⟩ := Set.mem_pow.1 hx
  simpa [List.prod_ofFn] using h (fun a => P a) fun a => (P a).2

end Pow

theorem w779198 {K σ A : Type} [Field K] [CommRing A] [Algebra K A]
    (ψ : MvPolynomial σ K →ₐ[K] A) {Z : Submodule K A} {B : MvPolynomial σ K}
    (h : ∀ a ∈ B.support, ψ (monomial a 1) ∈ Z) : ψ B ∈ Z := by
  rw [B.as_sum, map_sum]
  refine Z.sum_mem fun a ha => ?_
  rw [← mul_one (B.coeff a), ← smul_eq_mul, ← smul_monomial, map_smul]
  exact Z.smul_mem _ (h a ha)

end w403962
