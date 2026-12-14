import P.M21545
import P.M96370
import P.M01656

namespace w439130.v447140.v804606

noncomputable def w329012 (k H : ℕ) : ℕ := w707927 w851641 w645293 k H

noncomputable def w957789 (k H : ℕ) : ℕ := w114975 w851641 w645293 k H

private theorem w636341 : Computable fun q : ℕ × ℕ => w645293 q.1 q.2 :=
  (Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.snd Computable.snd)
      Computable.snd)).of_eq fun p => by simp only [w645293]; ring

theorem w846907 : w438141 w329012 :=
  (w843925 _ _ w670290 w555761).1

theorem w981653 : w682054 w957789 :=
  (w843925 _ _ w670290 w555761).2

theorem w642008 :
    ∃ N N' : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ N' ∧ w438141 N ∧
      w682054 N' :=
  w476052 w547858 _ w636341 w555761

theorem w351699 :
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, w622670 a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ w875853 a init m) :=
  w395580 w547858 _ w636341 w555761

end w439130.v447140.v804606
