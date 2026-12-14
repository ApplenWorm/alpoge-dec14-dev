import P.M56867
import P.M76392
import P.M69451

namespace w439130.v262029.w374723.w410618
open w439130.V.w618655 w439130.V.w214750

private theorem w526417 {G : ℕ → ℕ} (h : w767388 G) (loc : w855058 G v349236) (w733006 : w990610 G)
    {G' : ℕ → ℕ} (hG : ∀ b, w126701 G b ≤ G' b) : w236774 G' := by
  have k := w374404.w519636
  have t := w374404.w233444
  have up : ∀ {i : ℕ}, i ≤ 99 → ∀ b, G^[99 ^ i] b ≤ G' b := fun hi b =>
    (h.w111181 hi b).trans (hG b)
  have w413949 : w855058 G^[99 ^ 0] w771794 := fun _ h' => (loc _ h').1
  have fr := h.w858901 0 fun _ h' => t.frames k.le _ _ h' (w413949.at h 0).2.2.1 (w413949.at h 0).2.2.2.1 w733006
  have w814766 := h.w858901 1 fun _ h' => t.quot _ _ h' (w413949.at h 1).2.2.1 (fr.at h 1)
  have tm := h.w858901 2 fun _ h' => t.w982453 _ _ h' (w814766.at h 2)
  have w511031 := h.w858901 1 fun _ h' => t.field _ _ h' (w413949.at h 1).1 (w413949.at h 1).2.2.2.2.2.2.2.2.1 (fr.at h 1)
  have w985925 := h.w858901 2 fun _ h' => t.w135156 k.sum k.count _ _ h' (w413949.at h 2).1 (w413949.at h 2).2.2.2.2.2.2.2.1
    (w413949.at h 2).2.2.2.2.2.2.2.2.2 (w511031.at h 2)
  exact ⟨fr _ (up (by norm_num)), tm _ (up (by norm_num)), t.w342749 k.dual k.ext _ (w985925 _ (up (by norm_num)))⟩

theorem w562787 (w060883 : w330611) : w625715 := by
  intro A base G' hG'
  have ⟨hA, _, loc, _⟩ := base
  have w733006 : w990610 (w126701^[8] A) := w060883 A base _ fun _ => le_rfl
  have hG : ∀ b, w126701 (w126701^[8] A) b ≤ G' b := fun b => by
    have := hG' b
    rwa [Function.iterate_succ_apply'] at this
  exact w526417 (hA.w812168 8) (w577203 hA loc 8) w733006 hG

end w439130.v262029.w374723.w410618
