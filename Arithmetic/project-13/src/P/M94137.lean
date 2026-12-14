import Mathlib
import P.M71087

noncomputable section
namespace w439130.D
open NumberField Polynomial

abbrev w387038 (F : Type) [Field F] := MvPolynomial (Fin 2) F

section Defs
variable {F : Type} [Field F]

end Defs

section w075803
variable {F : Type} [Field F] [NumberField F]
def v088786 {σ : Type} (P : MvPolynomial σ F) : ℝ := ∑ m ∈ P.support, w351061.ht (P.coeff m)
end w075803

end w439130.D

end

noncomputable section
namespace w439130.D
open Polynomial

section Weight
variable {K : Type} [Field K]

def w916944 (a : ℕ) (n : ℤ) (u : (w387038 K)[X]) : Prop :=
  ∀ i : ℕ, (u.coeff i).IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n - a * i)

namespace w916944
variable {a : ℕ}

private theorem v674953 (m : ℤ) (p : w387038 K) :
    p ∈ MvPolynomial.weightedHomogeneousSubmodule K (fun _ => (1 : ℤ)) m ↔
      p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) m :=
  MvPolynomial.mem_weightedHomogeneousSubmodule K _ m p

theorem v665726 (n : ℤ) : w916944 a n (0 : (w387038 K)[X]) := by
  intro i d hd
  simp at hd

theorem mul {n m : ℤ} {u v : (w387038 K)[X]} (hu : w916944 a n u) (w573381 : w916944 a m v) :
    w916944 a (n + m) (u * v) := by
  intro k
  rw [coeff_mul, ← v674953]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hxk : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have he : n + m - a * (k : ℤ) = (n - a * (x.1 : ℤ)) + (m - a * (x.2 : ℤ)) := by
    rw [← hxk]; push_cast; ring
  rw [v674953, he]
  exact (hu x.1).mul (w573381 x.2)

end w916944

end Weight

end w439130.D

end
