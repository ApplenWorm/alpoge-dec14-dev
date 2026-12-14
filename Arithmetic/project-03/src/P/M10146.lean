module
public import P.M15964

@[expose] public section

universe u

namespace w439130.w611278.v100749

open w768258

private lemma w584440 {ι B : Type*} [CommRing B] (J : Finset ι) :
    w964890 J (0 : w529999 ι B) := by
  simp [w964890]

private lemma w517768 {ι B : Type*} [Fintype ι] [CommRing B] (m : ℤ) :
    w257541 m (0 : w529999 ι B) := by
  simp [w257541]

theorem w591351 : w417361.{u} := by
  intro w573381 ι B _ _ _ C j n m e he hhom
  classical
  have hlift := fun J => w573381 ι B C j J m (e J) (he.w658189 J) (hhom J)
  refine ⟨fun J => if J.card = n then (hlift J).choose else 0, ⟨fun J w513829 => ?_, fun J l => ?_⟩,
    fun J l => ?_, funext fun J => ?_⟩
  · by_contra h
    exact w513829 (by simp [h])
  · split_ifs
    · exact (hlift J).choose_spec.1 l
    · exact w584440 J
  · dsimp only
    split_ifs
    · exact (hlift J).choose_spec.2.1 l
    · exact w517768 _
  · by_cases h : J.card = n
    · simp only [w617093, h, reduceIte]
      exact (hlift J).choose_spec.2.2
    · have he0 : e J = 0 := by
        by_contra h0
        exact h (he.card_eq J h0)
      simp [w617093, h, he0]

end w439130.w611278.v100749
