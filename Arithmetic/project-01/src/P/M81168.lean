import P.M36587
import P.M64067
import P.M04057

set_option autoImplicit false
namespace w258468.w338631
open MvPolynomial
theorem w326192 (dom : w957154.A.w390190) (K : w419881.w688233.w032377) (w553964 : w419881.w688233.w938007) (exs : w419881.v801397.w362864) (w812138 : w419881.w585076) (w102498 : w419881.w999032) : w258468.w671498 := by
  obtain ⟨L⟩ := w553964
  refine (w872068.w338631.w156154 K exs L dom w812138 w102498 fun _ _ _ _ => w419881.w577899.w227492).imp fun g h => ⟨h.1, fun σ ι κ _ _ α π q w l hq hw => ?_⟩
  cases isEmpty_or_nonempty κ
  · exact fun x hx P hP => hx P (by rw [eq_C_of_isEmpty P, totalDegree_C]; exact Nat.zero_le _) hP
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ι) (β := Fin σ) (by rw [Fintype.card_fin]; omega)
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le (α := κ) (β := Fin σ) (by rw [Fintype.card_fin]; omega)
  exact w872068.w338631.v040221 f s _ (Function.leftInverse_invFun s.injective) π q w (h.2 _ _ le_rfl α _ _ _ (fun a => (totalDegree_rename_le _ _).trans (hq a))
    ((totalDegree_rename_le _ _).trans hw))
end w258468.w338631
