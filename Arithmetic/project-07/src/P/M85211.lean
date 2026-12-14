module
public import P.M24388

@[expose] public section

namespace w439130.w979832.w424628

theorem w999235 : w624839 := by
  intro I I' s c h
  unfold w283574
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Fintype.piFinset_subset _ _ fun _ => h))

end w439130.w979832.w424628
