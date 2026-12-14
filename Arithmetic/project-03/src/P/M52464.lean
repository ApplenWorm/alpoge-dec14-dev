module
public import P.M15964

public section

universe u

namespace w439130.w611278.v100749

open w768258

private theorem w798816 (hloc : w044124.{u})
    (hlift : w199100.{u})
    {ι B : Type u} [Fintype ι] [LinearOrder ι] [CommRing B] {C : w768258 ι B} {j : ℕ}
    {d₀ : ℤ} (hC : C.w219418 j d₀) {n : ℕ} {m : ℤ}
    {w : Finset ι → Fin (C.rank (j + 1)) → w529999 ι B} (hn : 1 ≤ n) (hw : w496534 n w)
    (w291673 : w614657 (C.v387757 (j + 1) m) w) (hw0 : C.w617093 j w = 0)
    (J : Finset ι) :
    ∃ v : Fin (C.rank (j + 2)) → w529999 ι B, (J.card ≠ n → v = 0) ∧
      (∀ l, w964890 J (v l)) ∧ (∀ l, w257541 (C.v387757 (j + 2) m l) (v l)) ∧
      ((C.diff (j + 1)).map (w663971 ι B)).mulVec v = w J := by
  by_cases w513829 : J.card = n
  · obtain ⟨v, w087302, w573381⟩ := hloc ι B C j d₀ hC J (Finset.card_pos.1 (by omega)) m (w J)
      (hw.w658189 J) (w291673 J) (congrFun hw0 J)
    obtain ⟨v', w555963, w804333, hv'⟩ := hlift ι B C (j + 1) J m v w087302 (w573381 ▸ w291673 J)
    exact ⟨v', fun h => absurd w513829 h, w555963, w804333, hv'.trans w573381⟩
  · have w976717 : w J = 0 := not_imp_comm.1 (hw.card_eq J) w513829
    refine ⟨0, fun _ => rfl, fun l => ?_, fun l => ?_, by simp [w976717]⟩ <;>
      simp [w964890, w257541]

theorem w193052 : w348211 := by
  intro hloc hlift ι B _ _ _ C j d₀ hC n m w hn hw w291673 hw0
  choose v w961853 w087302 w735866 w573381 using w798816 hloc hlift hC hn hw w291673 hw0
  exact ⟨v, ⟨fun J w513829 => not_imp_comm.1 (w961853 J) w513829, w087302⟩, w735866, funext w573381⟩

end w439130.w611278.v100749
