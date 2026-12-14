import P.M10298
import P.M26754
set_option autoImplicit false

namespace w249175.P
theorem w336717 : w249175.w818606 := by
  intro v r r' A A' S T l l' α α' d d' t w702372 h h' α0 b
  have n : ∀ (B : Matrix (Fin r) (Fin r) Q) i j, v (B i j) ≤ v558972 v (B i) := fun B i j => le_ciSup (f := fun j => v (B i j)) (Finite.bddAbove_range _) j
  by_cases u : IsNonarchimedean v
  · exact w767836.v044035 v (w := fun _ => 1) (fun _ => zero_le_one) (w767836.w173738 v u) (fun _ => by rw [wt, if_pos u, one_pow, mul_one]) (n A) (n A') d d' t w702372 h h' α0 b
  · exact w767836.v044035 v (w := fun m => m) (fun _ => Nat.cast_nonneg _) (w767836.v754230 v) (fun q => by
      rw [wt, if_neg u]
      exact_mod_cast w767836.v952775 q) (n A) (n A') d d' t w702372 h h' α0 b
end w249175.P
