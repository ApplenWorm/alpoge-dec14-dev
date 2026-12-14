import P.M89598
noncomputable section
namespace w439130.w618655
open MvPolynomial w054604

theorem w672547 : w252993 := by
  intro T D
  have w384032 := T.bounded
  exact {
    graph := w664662 D
    eq := w465096 D
    ne := fun h h' => D.not (w465096 D h h')
    zero := w231796 w384032 D
    one := w010890 w384032 D
    nat := w717440 w384032 D
    int := w005830 w384032 D
    add := w156571 w384032 D
    sub := w642585 w384032 D
    neg := w791226 w384032 D
    mul := w342590 w384032 D
    inv := w906650 w384032 D
    div := w211889 w384032 D
    pow := w800674 w384032 D
    ite := w048566 D
    sum := w574809 w384032 D
    prod := w772285 w384032 D
    det := w744211 w384032 D
    aeval := w053247 w384032 D
    elim := w233480
    indep := w833324 w384032 D }

end w439130.w618655
