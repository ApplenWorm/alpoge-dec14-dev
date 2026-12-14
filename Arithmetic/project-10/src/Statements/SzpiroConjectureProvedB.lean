import Statements.SzpiroConjecture
import P.M04824

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

set_option smartUnfolding false in
theorem w266767.w280367 : @SzpiroConjecture.AbcStatement.tower = @_root_.w351061.w719260 := rfl

theorem w266767.w685450 :
    @SzpiroConjecture.Corollaries.ConductorCount.HasCoefficientOrders = @_root_.w387988.w007212.w022120 ∧
    @SzpiroConjecture.Corollaries.ConductorCount.HasCuspAtOrigin = @_root_.w387988.w007212.w233671 ∧
    @SzpiroConjecture.Corollaries.ConductorCount.cubicDisc = @_root_.w387988.w007212.w416330 ∧
    @SzpiroConjecture.Corollaries.ConductorCount.HasStarOrders = @_root_.w387988.w007212.w213565 ∧
    @SzpiroConjecture.Corollaries.ConductorCount.SatisfiesStarCondition = @_root_.w387988.w007212.w195938 ∧
    @SzpiroConjecture.Corollaries.ConductorCount.IsModelOf = @_root_.w387988.w007212.w990196 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem w266767.w049004 : @SzpiroConjecture.Corollaries.IsGloballyMinimal = @_root_.w387988.w588313 := rfl

theorem w266767.w168392 : @SzpiroConjecture.Corollaries.sizeRoot = @_root_.w387988.w707298 := rfl

theorem w266767.w382389 : @SzpiroConjecture.Arithmetic.ExplicitConstantsForm.integerConstant = @_root_.w439130.w363232.w704592 := by
  funext n
  unfold SzpiroConjecture.Arithmetic.ExplicitConstantsForm.integerConstant _root_.w439130.w363232.w704592
  rw [w266767.w280367]

theorem w266767.w333539 : @SzpiroConjecture.Corollaries.ConductorCount.oggValues = @_root_.w387988.w007212.w125112 := by
  funext p _ E
  ext f
  constructor
  · rintro ⟨W, κ, h1, h2, h3⟩
    rcases κ with n | _ | _ | _ | n | _ | _ | _
    · exact ⟨W, _root_.w387988.w007212.w594332.w316087 n, h1, h2, h3⟩
    · exact ⟨W, _root_.w387988.w007212.w594332.w795114, h1, h2, h3⟩
    · exact ⟨W, _root_.w387988.w007212.w594332.w832021, h1, h2, h3⟩
    · exact ⟨W, _root_.w387988.w007212.w594332.w312668, h1, h2, h3⟩
    · cases n with
      | zero => exact ⟨W, _root_.w387988.w007212.w594332.w401001 0, h1, h2, h3⟩
      | succ n => exact ⟨W, _root_.w387988.w007212.w594332.w401001 (n + 1), h1, h2, h3⟩
    · exact ⟨W, _root_.w387988.w007212.w594332.w164508, h1, h2, h3⟩
    · exact ⟨W, _root_.w387988.w007212.w594332.w254273, h1, h2, h3⟩
    · exact ⟨W, _root_.w387988.w007212.w594332.w977806, h1, h2, h3⟩
  · rintro ⟨W, κ, h1, h2, h3⟩
    rcases κ with n | _ | _ | _ | n | _ | _ | _
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeI n, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeII, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIII, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIV, h1, h2, h3⟩
    · cases n with
      | zero => exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIStar 0, h1, h2, h3⟩
      | succ n => exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIStar (n + 1), h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIVStar, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIIIStar, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIIStar, h1, h2, h3⟩

theorem w266767.w268921 : @SzpiroConjecture.Corollaries.ConductorCount.conductorExponent = @_root_.w387988.w007212.w171622 := by
  funext p _ E
  unfold SzpiroConjecture.Corollaries.ConductorCount.conductorExponent _root_.w387988.w007212.w171622
  rw [w266767.w333539]

theorem w266767.w716796 : @SzpiroConjecture.Corollaries.ConductorCount.conductor = @_root_.w387988.w007212.v579723 := by
  funext E
  unfold SzpiroConjecture.Corollaries.ConductorCount.conductor _root_.w387988.w007212.v579723
  first
    | (rw [w266767.w268921]; done)
    | (rw [w266767.w268921]; rfl)

theorem w266767.w118672 : SzpiroConjecture.OverRationals =
    (type_of% fun n W hΔ hW B hB => (@w439130.v850939.v215566.w066376 n W hΔ hW B hB).1) := by
  unfold SzpiroConjecture.OverRationals
  first
    | (rw [w266767.w716796, w266767.w382389, w266767.w168392, w266767.w049004]; done)
    | (rw [w266767.w716796, w266767.w382389, w266767.w168392, w266767.w049004]; rfl)

theorem w266767.w765667 : SzpiroConjecture.OverRationals :=
  w266767.w118672.mpr fun n W hΔ hW B hB => (@w439130.v850939.v215566.w066376 n W hΔ hW B hB).1
