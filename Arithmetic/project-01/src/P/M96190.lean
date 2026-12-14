import P.M75688
import P.M78242

namespace w595962

open w807688

theorem w826213 : ∃ _ : Primcodable w340002, w196296 :=
  have ⟨i, h, _⟩ := w823596.w892275
  ⟨i, h.add, h.mul⟩

theorem w993157 [Primcodable w340002] (field : w196296) {β : ℕ → ℕ} (hβ : Computable β)
    (sound : w842928) (complete : w429499 β) (search : w979083) : w162278 β := by
  obtain ⟨H, hH, complete⟩ := complete
  obtain ⟨R, hR, search⟩ := search field
  refine ⟨fun x => (List.range (β x.2 + 1)).flatMap fun g => R (x, g, H x.2), w823596.w686899.v622743
    (w823596.w686899.v377363 (w823596.w686899.add (hβ.comp .snd) (.const 1))) (h := fun (x : w340002 × ℕ) g => R (x, g, H x.2))
    (hR.comp (Computable.fst.pair (Computable.snd.pair (hH.comp (Computable.snd.comp .fst))))),
    fun α n _ h₂ deg w739387 => ⟨fun x hx => ?_, fun A good => ?_⟩⟩
  · obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨k, m, c, valid, w634773⟩ := (search α n g (H n)).1 x hx
    obtain ⟨A, good, w561058⟩ := sound g k m c _ n h₂ valid
    exact ⟨A, ⟨good.1.trans (Nat.lt_succ_iff.1 (List.mem_range.1 hg)), good.2⟩, w634773 A w561058⟩
  · obtain ⟨k, m, c, valid, small, w561058⟩ := complete _ n A h₂ deg w739387 good
    obtain ⟨x, hx, w634773⟩ := (search α n _ (H n)).2 k m c valid small
    exact ⟨x, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hx⟩, w634773 A w561058⟩

end w595962
