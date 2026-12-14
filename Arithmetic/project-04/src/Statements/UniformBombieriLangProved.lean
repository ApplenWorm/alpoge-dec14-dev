import Statements.UniformBombieriLang
import P.M99965

theorem w823025.w685450 :
    @UniformBombieriLang.DynamicalSetting.Closed = @_root_.w848704.v556251 ∧
    @UniformBombieriLang.DynamicalSetting.Irred = @_root_.w848704.w508020 ∧
    @UniformBombieriLang.UniformPoints.PointBounds.Lang = @_root_.w258468.v819083.w805659 ∧
    @UniformBombieriLang.BirationalTypes.Regular = @_root_.GT.v703907 ∧
    @UniformBombieriLang.BirationalTypes.GeneralType = @_root_.GT.w909576 ∧
    @UniformBombieriLang.UniformBounds.GeneralPosition.CutOutInWeight = @_root_.w803620.v893965.v468098 ∧
    @UniformBombieriLang.UniformBounds.GeneralPosition.Dominates = @_root_.w803620.v893965.w685947 ∧
    @UniformBombieriLang.UniformBounds.GeneralPosition.points = @_root_.w803620.v893965.v566686 ∧
    @UniformBombieriLang.UniformPoints.PointBounds.Uniformly = @_root_.w258468.v819083.w096640 ∧
    @UniformBombieriLang.UniformPoints.PointBounds.Uniform = @_root_.w258468.v819083.v419420 ∧
    @UniformBombieriLang.UniformPoints.PointBounds.Count = @_root_.w258468.v819083.v028199 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem w823025.w118672 : UniformBombieriLang.Statement = ((type_of% @w395926.v656763) ∧ (type_of% @w395926.v551462) ∧ (type_of% @w395926.v655071)) :=
  rfl

theorem w823025.w765667 : UniformBombieriLang.Statement :=
  w823025.w118672.mpr ⟨w395926.v656763, w395926.v551462, w395926.v655071⟩
