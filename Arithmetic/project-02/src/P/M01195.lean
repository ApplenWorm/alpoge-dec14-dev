import P.M08963

noncomputable section

namespace w439130.w034418.v610620

open w902588 IntermediateField Module Set
open scoped NNReal Classical

theorem w764860 : w385347 := by
  intro F M _ _ _ r I h A B hA hB
  obtain ⟨c, hc⟩ := h.low A hA
  refine ⟨c, fun n => ?_⟩
  have h0 : ∀ j : ℕ, (n + c) • v510590 id A - j • v510590 id B ≤ (n + c) • v510590 id A := fun j =>
    sub_le_self _ (nsmul_nonneg (w259036 id B) j)
  have h1 : ∀ j d : ℕ, w964388 F (w950745 F ((n + c) • v510590 id A - j • v510590 id B)) d →
      w964388 F (w950745 F ((n + c) • v510590 id A)) (d + j * (I (Fin.cons B fun _ => A) * (n + c + r).choose r)) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro d hd
      rw [succ_nsmul, ← sub_sub] at hd
      exact (ih _ (h.cut A B hA hB (n + c) _ d (h0 j) hd)).mono subset_rfl (le_of_eq (by ring))
  obtain ⟨d, h2, h3⟩ := ((h.upper A hA (n + c)).mono (w950745.mono (h0 (n + c))) le_rfl).w345183
  exact ⟨d, by rwa [smul_sub], h1 _ d h3 _ (hc n)⟩

end w439130.w034418.v610620
