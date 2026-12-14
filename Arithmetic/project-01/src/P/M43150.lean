import P.M93984
import P.M10941

noncomputable section

open MvPolynomial

namespace w675311.B

theorem w984405 : w639336 → w451000 := fun o N c d J _ => by
  obtain ⟨T, a, B, e, b, h⟩ := v739701.v044035 o.tov119115.tow566127 N c d J
  have v : ∀ {A : Type} [CommRing A] (G : J → v288669 N A) (w : v739701.U J N d), w236494 G (rename (fun u => (u.1, u.2.1)) w) = v739701.v657442 d G w := fun G w => eval₂_rename _ _ _ _
  refine ⟨⟨T.card, fun l => rename (fun u => (u.1, u.2.1)) (T.equivFin.symm l).1, fun L _ O G g => (a L O G g).trans (and_congr_right' ?_), B, e, b, fun l G R g r u x m n => ?_⟩⟩
  · simp only [v]
    exact T.equivFin.symm.surjective.exists
  rw [v]
  exact h _ G R g r u x m n

end w675311.B
