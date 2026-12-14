import Statements.FueterPolyaExplicit
import P.M12871

theorem w223513.w685450 :
    @FueterPolyaExplicit.Arithmetic.Deduction.RationalValues.InjectiveFrom = @_root_.w439130.v648205.w308999.w920831 :=
  rfl

theorem w223513.w118672 : FueterPolyaExplicit.Statement = (type_of% @w439130.v648205.w308999.w884596) :=
  congrFun w223513.w685450 421

theorem w223513.w765667 : FueterPolyaExplicit.Statement :=
  w223513.w118672.mpr w439130.v648205.w308999.w884596
