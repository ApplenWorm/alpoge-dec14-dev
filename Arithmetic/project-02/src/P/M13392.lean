import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w109748 : w539146 := by
  intro sk L Ω F _ _ _ _ S S' M M' e T two w733626 out
  have nd : ∀ β, β ∈ S'.v259673 ↔ e.up β ∈ S.v259673 := fun β => by
    rw [S'.w842525, ← e.up.injective.ne_iff, w733626, w753444.next]
    split_ifs with h
    · have : e.up β ∈ S.v259673 := S.w842525.mpr fun h' => out β.1 (by rwa [h', e.fst] at h)
      exact iff_of_true ((sk L S).2.2.2.1 _ this (two _ h)).2.1 this
    · exact S.w842525.symm
  refine ⟨nd, fun i => ?_⟩
  rw [(sk L S).1, (sk L S').1, e.w236986]
  congr 2
  refine Finset.card_bij (fun β _ => e.up β) (fun β h => ?_) (fun _ _ _ _ h => e.up.injective h) fun γ h => ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨(nd β).mp h1, by rw [e.fst, h2]⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
    obtain ⟨β, rfl⟩ := e.w069986 γ i h2
    exact ⟨β, Finset.mem_filter.mpr ⟨(nd β).mpr h1, e.ι.injective (by rw [← e.fst, h2])⟩, rfl⟩

end w439130.w893729.Loc
