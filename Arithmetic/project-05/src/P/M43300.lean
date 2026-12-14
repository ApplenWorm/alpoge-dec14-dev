module
public import P.M96904

@[expose] public section

noncomputable section
namespace w439130.w859866
open Polynomial

namespace w595232

theorem w670634 {f : ℤ[X]} (hf : f.natDegree = 0) (a : ℤ) : f.eval a = f.coeff 0 := by
  rw [eq_C_of_natDegree_eq_zero hf, eval_C, coeff_C_zero]

theorem w906304 {c : ℤ} (h : ∀ l : ℕ, l.Prime → ¬ ((l : ℤ) ^ 2 ∣ c)) : Squarefree c := by
  rw [← Int.squarefree_natAbs, Nat.squarefree_iff_prime_squarefree]
  intro l hl hdvd
  apply h l hl
  have : ((l * l : ℕ) : ℤ) ∣ c := Int.natCast_dvd.2 hdvd
  simpa [sq] using this

end w595232

open w595232 in
theorem w568082 : w595232 := by
  intro f _ w795580 hloc
  have hc : Squarefree (f.coeff 0) := by
    refine w906304 fun l hl => ?_
    obtain ⟨a, -, ha⟩ := hloc l hl
    rwa [w670634 w795580] at ha
  have w181343 : {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))} = {p : ℕ | p.Prime} := by
    ext p
    simp only [Set.mem_ofPred_eq, w670634 w795580, hc, and_true]
  rw [w181343]
  exact Nat.infinite_setOfPred_prime

end w439130.w859866
