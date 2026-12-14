module

public import P.M55825

@[expose] public section

namespace w920300

open scoped Classical

open Module


theorem w149394 {G : Type*} [Group G] [Fintype G] {V : Type*}
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (H : Subgroup G) (g : G) :
    ρ.character g * w780900 H 1 g = w376962 H (fun h => ρ.character (h : G)) g := by
  have hc : ∀ x : G, ρ.character (x⁻¹ * g * x) = ρ.character g := by
    intro x; rw [mul_assoc, Representation.char_mul_comm, mul_inv_cancel_right]
  simp only [w780900, w376962, MonoidHom.one_apply, Units.val_one]
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp [hc]

end w920300
