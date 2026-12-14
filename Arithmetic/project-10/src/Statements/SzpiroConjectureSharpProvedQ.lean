import Statements.SzpiroConjectureSharp
import P.M04824

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

set_option smartUnfolding false in
theorem w345333.w280367 : @SzpiroConjectureSharp.AbcStatement.tower = @_root_.w351061.w719260 := rfl

theorem w345333.w685450 :
    @SzpiroConjectureSharp.Corollaries.ConductorCount.HasCoefficientOrders = @_root_.w387988.w007212.w022120 ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.HasCuspAtOrigin = @_root_.w387988.w007212.w233671 ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.cubicDisc = @_root_.w387988.w007212.w416330 ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.HasStarOrders = @_root_.w387988.w007212.w213565 ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.SatisfiesStarCondition = @_root_.w387988.w007212.w195938 ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.IsModelOf = @_root_.w387988.w007212.w990196 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem w345333.w259046 : @SzpiroConjectureSharp.Corollaries.twoCubic = @_root_.w387988.w526547 := rfl

theorem w345333.w533604 : @SzpiroConjectureSharp.Corollaries.curveArea = @_root_.w387988.w019722 := rfl

theorem w345333.w199515 : @SzpiroConjectureSharp.Corollaries.faltingsHeightInt = @_root_.w387988.w217776 := rfl

theorem w345333.w985711 : @SzpiroConjectureSharp.Corollaries.nonsingularPoints = @_root_.w387988.w311478 := rfl

theorem w345333.w950283 : @SzpiroConjectureSharp.Corollaries.localIndex = @_root_.w387988.w111975 := rfl

theorem w345333.w292032 : @SzpiroConjectureSharp.Corollaries.tamagawaProduct = @_root_.w387988.w283458 := rfl

theorem w345333.w049004 : @SzpiroConjectureSharp.Corollaries.IsGloballyMinimal = @_root_.w387988.w588313 := rfl

theorem w345333.w168392 : @SzpiroConjectureSharp.Corollaries.sizeRoot = @_root_.w387988.w707298 := rfl

theorem w345333.w382389 : @SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant = @_root_.w439130.w363232.w704592 := by
  funext n
  unfold SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant _root_.w439130.w363232.w704592
  rw [w345333.w280367]

theorem w345333.w333539 : @SzpiroConjectureSharp.Corollaries.ConductorCount.oggValues = @_root_.w387988.w007212.w125112 := by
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
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeI n, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeII, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIII, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIV, h1, h2, h3⟩
    · cases n with
      | zero => exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIStar 0, h1, h2, h3⟩
      | succ n => exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIStar (n + 1), h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIVStar, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIIIStar, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIIStar, h1, h2, h3⟩

theorem w345333.w268921 : @SzpiroConjectureSharp.Corollaries.ConductorCount.conductorExponent = @_root_.w387988.w007212.w171622 := by
  funext p _ E
  unfold SzpiroConjectureSharp.Corollaries.ConductorCount.conductorExponent _root_.w387988.w007212.w171622
  rw [w345333.w333539]

theorem w345333.w716796 : @SzpiroConjectureSharp.Corollaries.ConductorCount.conductor = @_root_.w387988.w007212.v579723 := by
  funext E
  unfold SzpiroConjectureSharp.Corollaries.ConductorCount.conductor _root_.w387988.w007212.v579723
  first
    | (rw [w345333.w268921]; done)
    | (rw [w345333.w268921]; rfl)

theorem w345333.w118672 : SzpiroConjectureSharp.OverRationals =
    (type_of% @w439130.v850939.v215566.w066376) := by
  unfold SzpiroConjectureSharp.OverRationals
  first
    | (rw [w345333.w716796, w345333.w382389, w345333.w168392, w345333.w049004,
        w345333.w199515, w345333.w292032]; done)
    | (rw [w345333.w716796, w345333.w382389, w345333.w168392, w345333.w049004,
        w345333.w199515, w345333.w292032]; rfl)

theorem w345333.w765667 : SzpiroConjectureSharp.OverRationals :=
  w345333.w118672.mpr @w439130.v850939.v215566.w066376
