import P.M05258
import P.M40789
import P.M06896

namespace w403962.w820376.w552837
open w439130 w439130.V w820376.w057328 w439130.V.w618655

structure w018983 : Prop where
  w167067 : w255620
  w046266 : w652294
  choice : w242641
  sections : w133384
  model : w055664
  gate : w550665

theorem w074226 (s : w018983) (span : w494645.w923000) (bounded : w450958)
    (w727006 : w575420)
    (aux : w636801) (w951026 : w694892) (tensor : w579700) {a : ℕ}
    (point : w878190 a (v538031 a 6)) (formula : w517102 a (v538031 a 7)) :
        w855058 (v538031 a 8) (w203833 a) :=
  fun _ h => s.gate w727006 (s.choice s.w167067 s.w046266)
      (s.sections span s.w046266 aux w951026 tensor) a _ _
    (w818837 w727006 h) (s.model bounded w727006 a _ _ (w818837 w727006 fun _ => le_rfl) point) formula

structure w708439 : Prop where
  integer : w247201
  w208618 : w455043
  simple : w885250
  w930249 : w107927
  relation : w468889
  height : w647826
  mono : w096169
  w454279 : w342763
  w215121 : w679797
  step : w946554
  w691511 : w631774
  bound : w792729

theorem w388078 (s : w708439) (w727006 : w575420) (gate : ∀ a, w203833 a (v538031 a 8))
    (symbols : v625783)
    (hD : w759676.w393822 w759676.w393822.w888053) (w512847 : w759676.w558775
        w759676.w218129) (hM : w759676.w413586) :
    (∀ d n : ℕ, w351061.w725609 d (1 / (n + 1)) (w735854 d n)) ∧ w351061.w051818 :=
  have main := s.w691511 hD w512847 hM (s.step s.simple
    (s.w454279 s.w930249 s.relation) s.w215121 s.height s.mono symbols (s.w208618 w727006 s.integer gate))
  ⟨main, fun d n F _ _ hF x h0 h1 => (main d n F hF x h0 h1).trans
      (add_le_add le_rfl (Nat.cast_le.2 (s.bound d n)))⟩

end w403962.w820376.w552837
