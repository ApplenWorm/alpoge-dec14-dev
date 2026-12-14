import P.M57882
import P.M59941

open w439130.w772194.w739462

namespace w439130.w772194

theorem w234386 : w452097 := by
  intro hD k K κ ι _ _ _ _ _ _ _ n ξ t Δ Z c F G B w512847 hc hB a1 O hO
  classical
  by_contra w713276
  push Not at w713276
  obtain ⟨a0, -, ha0⟩ :=
    Finset.exists_max_image Finset.univ (fun a => O.valuation (w492717 ξ t (F a)))
    ⟨a1, Finset.mem_univ _⟩
  obtain ⟨w271445⟩ := ‹Nonempty κ›
  have hlt : ∀ j, O.valuation (w492717 ξ t (G j)) < O.valuation (w492717 ξ t (F a0)) :=
    fun j => (w713276 j).trans_le (ha0 a1 (Finset.mem_univ _))
  have w961853 : O.valuation (w492717 ξ t (F a0)) ≠ 0 := ne_bot_of_gt (hlt w271445)
  have w029106 : w492717 ξ t (F a0) ≠ 0 := fun h0 => w961853 (by rw [h0, map_zero])
  refine w617098 hD (fun B _ _ _ _ => w413744 k B) w512847 hc hB O hO a0 w029106
    (fun a => ?_) (fun j => ?_)
  · rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (ha0 a (Finset.mem_univ _)) zero_le
  · rw [map_div₀]
    exact (div_lt_one₀ (pos_iff_ne_zero.2 w961853)).2 (hlt j)

end w439130.w772194
