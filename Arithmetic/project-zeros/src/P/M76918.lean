module

public import P.M91716
public import P.M79939
public import P.M77420

@[expose] public section

namespace w920300

open scoped Classical

open Module


theorem w200920 : w984174 := by
  intro G _ _ V _ _ _ ρ
  obtain ⟨ι, _, H, a, hq, h1⟩ := w354272 G
  have key : ∀ g, ρ.character g =
      ∑ i ∈ Finset.univ, (a i : ℂ) * w376962 (H i) (fun h => ρ.character (h : G)) g := by
    intro g
    calc ρ.character g = ρ.character g * ∑ i, (a i : ℂ) * w780900 (H i) 1 g := by
          rw [h1 g, mul_one]
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← w149394]
          ring
  have hc : w965868 ρ.character := by
    have : w965868 (fun g =>
        ∑ i ∈ Finset.univ, (a i : ℂ) * w376962 (H i) (fun h => ρ.character (h : G)) g) := by
      refine w965868.w734524 _ _ fun i _ => w965868.w029762 _ (w965868.w376962 (H i) ?_)
      exact w003397 (hq i) (ρ.comp (H i).subtype)
    convert this using 1
    funext g
    exact key g
  exact hc

end w920300
