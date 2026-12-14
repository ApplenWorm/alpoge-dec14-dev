module
public import P.M40813

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870
open NumberField

private lemma w675639 {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} {s t : Set K} (h : s ⊆ t)
    {ω : ⋀[K]^g Ω[K⁄L]} (hω : w620455 L s ω) : w620455 L t ω := by
  obtain ⟨n, a, f, hm, rfl⟩ := hω
  exact ⟨n, a, f, fun j => ⟨h (hm j).1, fun i => h ((hm j).2 i)⟩, rfl⟩

public theorem w939066 : w724687 := by
  intro hN hP hL hR L R _ _ _ _ _ _ S _ A 𝒩 w610743 g hg ω
  ext c
  constructor
  · intro hc O hO w298347
    obtain ⟨z, hz⟩ : ∃ z, 𝒩.w461946 z ⊆ O := by
      rcases w610743 with h | h
      · exact hN L R S A 𝒩 h O hO w298347
      · exact hP L R S A 𝒩 h { O.toSubring with mem_or_inv_mem' := hO.1 } w298347
    exact w675639 hz (hc z)
  · intro hc z
    obtain ⟨O, hO, w490566, w298347⟩ := hL L R S A 𝒩 z
    have h := hR L A.v777681 g O (algebraMap L A.v777681 c • ω) hg hO
      fun O' w494166 hle => hc O' w494166 fun r => hle (w298347 r)
    rw [← w490566] at h
    exact h

end w439130.w611278.w681870
