import P.M90886

noncomputable section

namespace w439130.w559789

open Classical w439130.w469703 w439130.w057554 Equiv

theorem w278134 : w196558 := by
  intro hP hL hA hT h0 h1 K F _ _ _ _ _ D u hs hu B hB C
  obtain ⟨⟨I, hI⟩, w157548⟩ := hP K F D u hs hu B hB C
  have hI0 : I = ∅ := by
    by_contra w713276
    obtain ⟨σ, x, hm, hlt, w574403⟩ :=
      hL K F D u hs hu B hB C I (Set.nonempty_iff_ne_empty.2 w713276) hI
    rcases w574403 with rfl | rfl
    · exact hA K F D u hs hu B hB C hI σ x hm hlt
    · exact hT K F D u hs hu B hB C σ x hI hm hlt
  subst hI0
  refine ⟨hI, ?_⟩
  rcases w157548 with hd | hq
  · have w718974 : w731249 (fun _ => 7) := by
      refine ⟨fun _ => ⟨3, rfl⟩, ?_, fun σ => Or.inl ?_⟩
      · simp
        norm_num
      · simp [Nat.lcm_self]
        norm_num
    by_cases hz : ∃ x, ¬ w381277 D (C.S x).w579066 u
    · exact absurd hd (h0 K F D u hs hu B hB C hI hz _ w718974)
    · push Not at hz
      exact absurd hd (h1 K F D u hs hu B hB C hI hz _ w718974)
  · exact hq

end w439130.w559789
