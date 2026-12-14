import Statements.ShafarevichVarieties
import P.M27131

theorem w190838.w685450 :
    @ShafarevichVarieties.SmoothHypersurfaces.IsSmoothForm = @_root_.w341306.w209013 ∧
    @ShafarevichVarieties.SmoothHypersurfaces.subst = @_root_.w341306.subst ∧
    @ShafarevichVarieties.SmoothHypersurfaces.Quantitative.GoodReduction = @_root_.w341306.v690086.w060234 ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.cond = @_root_.w341306.w063834.v966035 ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.Szpiro = @_root_.w341306.w063834.w321121 ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.Count = @_root_.w341306.w063834.v028199 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem w190838.w118672 : ShafarevichVarieties.Hypersurfaces = ((type_of% @w099622.v655071) ∧ (type_of% @w099622.w408426)) :=
  rfl

theorem w190838.w765667 : ShafarevichVarieties.Hypersurfaces :=
  w190838.w118672.mpr ⟨w099622.v655071, w099622.w408426⟩
