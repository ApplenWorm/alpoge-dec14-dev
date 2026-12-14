import P.M44815
import P.M55610
set_option autoImplicit false
namespace w740347.w196953
open Submodule
theorem w814753 : w435170 := fun _ _ _ _ _ _ _ _ _ x X s _ h k => v461021.w814753 fun j => v461021.v122109 _ (span_le.2 (Set.range_subset_iff.2 k)) fun O o z => by
  obtain ⟨i, -, q⟩ := (Finset.le_sup_iff (pow_pos (O.valuation.pos_iff.2 z) s)).1
    ((pow_le_pow_left' (Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ j)) s).trans (h O o))
  exact ⟨X i, subset_span ⟨i, rfl⟩, q⟩
theorem w220956 : w618294 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j i t h => v461021.w220956 i t fun O o _ a b =>
  (h O o).trans (pow_le_pow_left' (max_le a (Finset.sup_le fun i _ => b i)) j)
end w740347.w196953
