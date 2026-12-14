module

public import P.M47837
public import P.M67832
public import P.M86677
public import P.M78089

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w904492

def w101588 : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]

def w182073 (q e : ℕ) : Matrix (Fin q) (Fin e) ℤ := trunc ℤ q e * w741098 w101588 e

theorem w313428 (K : Type) [Field K] (q e : ℕ) :
    w194193 (w004295 (OnePoint.infty : OnePoint K)) q e = w837720 K (w182073 q e) := by
  have hmul : w004295 (OnePoint.infty : OnePoint K) * w101588.map (Int.castRingHom K) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [w004295, w101588, Matrix.mul_apply, Fin.sum_univ_two]
  have hinv : (w741098 (w004295 (OnePoint.infty : OnePoint K)) e)⁻¹ =
      w741098 (w101588.map (Int.castRingHom K)) e := by
    apply Matrix.inv_eq_left_inv
    rw [← w582074, hmul, w593872]
  have w592256 : (trunc ℤ q e).map (Int.castRingHom K) = trunc K q e := by
    ext i j
    simp [trunc]
  unfold w194193 w182073
  rw [hinv]
  show _ = (trunc ℤ q e * w741098 w101588 e).map (Int.castRingHom K)
  rw [Matrix.map_mul, w592256, w902598]

variable (P : Nat.Primes)

theorem w423107 : Function.Injective (w392221 P) := by
  intro v w hvw
  have h := (CharP.natCast_eq_natCast (w637941 P) (P : ℕ)).1 hvw
  exact ZMod.val_injective _ (Nat.ModEq.eq_of_lt_of_lt h (ZMod.val_lt v) (ZMod.val_lt w))

theorem w333535 : Function.Injective (w155892 P) := fun _ _ h => w423107 P (OnePoint.coe_injective h)

theorem w130039 (v : ZMod P) : w155892 P v ≠ OnePoint.infty := OnePoint.coe_ne_infty _

open Classical in
def w517310 : Finset (OnePoint (w637941 P)) := insert OnePoint.infty (Finset.univ.image (w155892 P))

theorem w593431 {β : Type} [AddCommMonoid β] (f : OnePoint (w637941 P) → β) :
    ∑ s ∈ w517310 P, f s = f OnePoint.infty + ∑ v : ZMod P, f (w155892 P v) := by
  classical
  unfold w517310
  rw [Finset.sum_insert, Finset.sum_image (fun a _ b _ h => w333535 P h)]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  exact fun v => w130039 P v

theorem w128224 {α β : Type} [AddCommMonoid β] (N : Finset α) (f : α → β) :
    ∑ i : Fin N.card, f (N.equivFin.symm i).1 = ∑ s ∈ N, f s := by
  rw [← Finset.sum_coe_sort N f]
  exact Equiv.sum_comp N.equivFin.symm (fun x => f x.1)

end w883580
