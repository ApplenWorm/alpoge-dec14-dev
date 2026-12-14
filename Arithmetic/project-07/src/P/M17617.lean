module
public import P.M84528
public import P.M04792
public import P.M82361
public import P.M24033

@[expose] public section

namespace w387988.w624524
open w439130.V.w618655 w439130.V.w214750 w387988.w233111

theorem w608435 : w897473.w602133 := w897473.w671944

theorem w488857 : w897473.w061281 := w897473.w726103

theorem w033279 (c : w011933) (e : w211980) (fibre : w915486) :
    Computable w053953 ∧ w897473.w669514 w053953 := by
  have f : w054166 (w126701^[1] w958404) :=
    (fibre _ _ (w255452 e.1 0 1 0)).1 (e.2.2 _ fun _ => le_rfl).all.1
  exact ⟨w726273 c e.2.1 6, (w897473.w671944 _ _ (w255452 e.1 1 5 0)).1 f⟩

theorem w635262 {G : ℕ → ℕ} (h : w767388 G) (frames : w291154 G G) (fibre : w915486) :
    w897473.w101778 (w126701^[7] G) ∧ w897473.w174758 (w126701^[7] G) := by
  have j₁ : v383889 1 G (w126701^[1] G) := w255452 h 0 1 0
  have w465851 : v383889 5 (w126701^[1] G) (w126701^[7] G) := w255452 h 1 5 1
  exact (w897473.w671944 _ _ w465851).2 ((fibre _ _ j₁).2 frames)

theorem w294033 (c : w011933) (e : w313652) (fibre : w915486) :
    Computable w696583 ∧ w897473.w101778 w696583 ∧ w897473.w174758 w696583 := by
  unfold w696583
  exact ⟨w726273 c e.2.1 7, w635262 e.1 (e.2.2 _ fun _ => le_rfl).all.1 fibre⟩

theorem w153903 (c : w011933) (e : w211980) (fibre : w915486)
    (integral : Integral.w602133) : Computable w053953 ∧ w897473.w669514 w053953 ∧
      Integral.w194875 (w053953 0) ∧ Integral.w284652 w053953 ∧
        Integral.w713787 w053953 :=
  w246461 c e fibre w897473.w671944 integral

theorem w002661 (c : w011933) (e : w313652) (fibre : w915486)
    (integral : Integral.w602133) (w948472 : w295499.w602133) : Computable w696583 ∧
      w897473.w101778 w696583 ∧ w897473.w174758 w696583 ∧
      Integral.w089154 w696583 ∧ Integral.w145467 w696583 ∧
      w295499.w911438 (w696583 0) ∧ w295499.w457166 (w696583 0) :=
  w388078 c e fibre w897473.w671944 integral w948472

end w387988.w624524
