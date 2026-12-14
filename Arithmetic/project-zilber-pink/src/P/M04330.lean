import P.M08444
import P.M41495

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial
open w439130.E.w735106.w990668

namespace w982419

theorem w508516 {ι : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n k : ℕ) (τ : ι → ℝ) (m : ℕ)
    (c : WittVector p (w080701.w702044 p)) :
    w548559.w265716 (w290419 (ι := ι) (φ := Unit) (s := s) p (w080701.w702044 p) n k τ) 0 m
      (WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) (fun _ : w439130.E.w735106.w056039 ι Unit s => n)) c) := by
  have hk : ∀ x : w080701.w702044 p, algebraMap (w080701.w702044 p) (v129527 (w080701.w702044 p)
      (fun _ : w439130.E.w735106.w056039 ι Unit s => n)) x ∈
      (w290419 (ι := ι) (φ := Unit) (s := s) p (w080701.w702044 p) n k τ).F 0 := by
    intro x
    change _ ∈ weightedHomogeneousSubmodule _ _ _
    rw [mem_weightedHomogeneousSubmodule, MvPolynomial.algebraMap_eq]
    exact isWeightedHomogeneous_C _ _
  exact w548559.w265716.w220534 hk c

end w982419

open w982419 in
theorem w502265 : w982419 := by
  intro ι κ _ _ n s k τ u p _ ρ E hE i j _
  apply w149156
  have key : w548559.w265716 (w290419 (ι := ι) (φ := Unit) (s := s) p (w080701.w702044 p) n k τ) (E i : ℤ) j
      (w754248 p n (w126728 (s := s) n k τ E ρ u) (Sum.inl i)) := by
    simp only [w754248, w126728, w195741]
    rw [← coe_eval₂Hom, map_sum]
    refine w548559.w265716.v078602 fun a ha => ?_
    rw [coe_eval₂Hom, eval₂_monomial, Finsupp.prod]
    refine ((w508516 p n k τ j _).mul (w693423 _ _ _ (fun v => (w439130.E.w735106.w562748 n k τ v : ℤ))
      fun v _ => w295339 p _ n k τ v j)).v712382 ?_
    rw [zero_add, w130970, w288345 (φ := Unit) (s := s) n k τ _ a (hE i a ha)]
  have h := key j le_rfl
  rw [Nat.cast_mul, Nat.cast_pow]
  exact h

end w439130.w906888.w735106
