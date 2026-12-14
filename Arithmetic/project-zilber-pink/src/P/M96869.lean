module
public import P.M47972

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580
open w357961 w357961.w903466

variable {A : v746865}

def w584145 (Ps : Finset Nat.Primes) (x : Nat.Primes → A.M.F) : v746865.v001272 A where
  supp := Ps
  n := fun P => (A.pl P).v885041 (if P ∈ Ps then x P else 0)
  w907786 := fun P => ((A.pl P).w453492 _ 0).2.1

theorem w137198 (Ps : Finset Nat.Primes) (x : Nat.Primes → A.M.F) : (w584145 Ps x).supp = Ps := rfl

theorem w768452 {Ps : Finset Nat.Primes} (x : Nat.Primes → A.M.F) {P : Nat.Primes} (hP : P ∈ Ps) :
    (w584145 Ps x).n P = (A.pl P).v885041 (x P) := by
  simp [w584145, hP]

theorem w227355 {Ps : Finset Nat.Primes} (x : Nat.Primes → A.M.F) (M : Nat.Primes → ℝ)
    (hM : ∀ P ∈ Ps, w225675 (x P).w219048 ≤ M P) : w606687 (w584145 Ps x) ≤ ∑ P ∈ Ps, Real.log P * M P := by
  unfold w606687
  rw [w137198]
  refine Finset.sum_le_sum fun P hP => ?_
  rw [w768452 x hP, (A.pl P).w128974]
  exact mul_le_mul_of_nonneg_left (hM P hP) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))

end w883580
