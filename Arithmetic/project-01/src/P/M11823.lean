import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M46760
import P.M27523
import P.M73137
import P.M95339
import P.M83975
import P.M71913

namespace w242173.K

open Complex ComplexConjugate
open w217432 MvPolynomial
variable {κ N : ℕ} {ι : w340002 →+* ℂ} {σ : RingAut ℂ} {τ τ' : ℂ}

theorem w221677 {x : ℂ}
    (h : {y | ∃ ψ : RingAut ℂ, (∀ a, ψ (ι a) = ι a) ∧ y = ψ x}.Finite) : x ∈ ι.range := by
  let := ι.toAlgebra
  by_contra hx
  obtain ⟨ψ, h1, h2⟩ := w208613 (k := w340002) (a := x) fun ha =>
    hx (minpoly.mem_range_of_degree_eq_one w340002 x
      (IsAlgClosed.degree_eq_one_of_irreducible w340002 (minpoly.irreducible ha.isIntegral)))
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => x + n)
    (fun a b e => by simpa using e) (fun n => ?_) h
  induction n with
  | zero => exact ⟨1, fun _ => rfl, by simp⟩
  | succ n ih =>
    obtain ⟨χ, c1, c2⟩ := ih
    refine ⟨χ.trans ψ, fun a => (congrArg ψ (c1 a)).trans (h1 a), ?_⟩
    rw [RingEquiv.trans_apply, ← c2, map_add, h2, map_natCast]
    push_cast
    ring

end w242173.K
