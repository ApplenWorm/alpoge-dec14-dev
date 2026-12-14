import Statements.FueterPolyaConjecture
import P.M90531

theorem w484705.w685450 :
    @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.NoRatPairing = @_root_.w439130.v648205.w308999.w906681 ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.RatInjective = @_root_.w439130.v648205.w308999.w061301 :=
  ⟨rfl, rfl⟩

theorem w484705.w468242 : @FueterPolyaConjecture.Arithmetic.ConstantTuple.constantSizeC = @_root_.w439130.w949381.w468242 := rfl

theorem w484705.w472919 : @FueterPolyaConjecture.Arithmetic.BoundConstants.ConstantFamily.comparisonConstant = @_root_.w439130.E.w497490.w472919 := rfl

theorem w484705.w780137 : @FueterPolyaConjecture.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal = @_root_.w439130.E.w497490.w780137 := by
  delta FueterPolyaConjecture.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal _root_.w439130.E.w497490.w780137
  rw [w484705.w472919]

theorem w484705.w933082 : @FueterPolyaConjecture.Arithmetic.BoundConstants.auxiliaryConstant = @_root_.w439130.E.w933082 := rfl

theorem w484705.w815907 : @FueterPolyaConjecture.Arithmetic.BoundConstants.constantM = @_root_.w439130.E.w815907 := rfl

theorem w484705.w305122 : @FueterPolyaConjecture.Arithmetic.BoundConstants.constantC = @_root_.w439130.E.w305122 := by
  delta FueterPolyaConjecture.Arithmetic.BoundConstants.constantC _root_.w439130.E.w305122
  rw [w484705.w468242]

theorem w484705.w295084 : @FueterPolyaConjecture.Arithmetic.BoundConstants.constantH = @_root_.w439130.E.w295084 := rfl

theorem w484705.w963279 : @FueterPolyaConjecture.Arithmetic.BoundConstants.derivativeConstant = @_root_.w439130.E.w963279 := by
  delta FueterPolyaConjecture.Arithmetic.BoundConstants.derivativeConstant _root_.w439130.E.w963279
  rw [w484705.w815907, w484705.w305122, w484705.w295084]

theorem w484705.w858269 : @FueterPolyaConjecture.Arithmetic.BoundConstants.constantZero = @_root_.w439130.E.w858269 := by
  delta FueterPolyaConjecture.Arithmetic.BoundConstants.constantZero _root_.w439130.E.w858269
  rw [w484705.w780137, w484705.w933082, w484705.w963279]

theorem w484705.w066321 : @FueterPolyaConjecture.Arithmetic.primitiveElementConstant = @_root_.w439130.w066321 := rfl

theorem w484705.w148855 : @FueterPolyaConjecture.Arithmetic.normFormConstant = @_root_.w439130.w148855 := rfl

theorem w484705.cRel : @FueterPolyaConjecture.Arithmetic.kappa1 = @_root_.w439130.w330191 := rfl

theorem w484705.w949398 : @FueterPolyaConjecture.Arithmetic.blockSize = @_root_.w439130.w949398 := by
  delta FueterPolyaConjecture.Arithmetic.blockSize _root_.w439130.w949398
  rw [w484705.w066321, w484705.w148855, w484705.cRel]

theorem w484705.w420466 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa2 = @_root_.w439130.v447140.v804606.w420466 := rfl

theorem w484705.w087953 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa3 = @_root_.w439130.v447140.v804606.w087953 := rfl

theorem w484705.w780044 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa4 = @_root_.w439130.v447140.v804606.w780044 := rfl

theorem w484705.w818331 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa5 = @_root_.w439130.v447140.v804606.w818331 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa5 _root_.w439130.v447140.v804606.w818331
  rw [w484705.w780044]

theorem w484705.w051587 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa6 = @_root_.w439130.v447140.v804606.w051587 := rfl

theorem w484705.w530183 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa7 = @_root_.w439130.v447140.v804606.w530183 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa7 _root_.w439130.v447140.v804606.w530183
  rw [w484705.w051587]

theorem w484705.w786239 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa8 = @_root_.w439130.v447140.v804606.w786239 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa8 _root_.w439130.v447140.v804606.w786239
  rw [w484705.w051587, w484705.w530183]

theorem w484705.w852908 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa9 = @_root_.w439130.v447140.v804606.w852908 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa9 _root_.w439130.v447140.v804606.w852908
  rw [w484705.w786239]

theorem w484705.w907265 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa10 = @_root_.w439130.v447140.v804606.w907265 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa10 _root_.w439130.v447140.v804606.w907265
  rw [w484705.w051587, w484705.w852908]

theorem w484705.w493496 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa11 = @_root_.w439130.v447140.v804606.w493496 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa11 _root_.w439130.v447140.v804606.w493496
  rw [w484705.w786239, w484705.w852908]

theorem w484705.w391680 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa12 = @_root_.w439130.v447140.v804606.w391680 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa12 _root_.w439130.v447140.v804606.w391680
  rw [w484705.w818331, w484705.w907265, w484705.w493496]

theorem w484705.w851471 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa13 = @_root_.w439130.v447140.v804606.w851471 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa13 _root_.w439130.v447140.v804606.w851471
  rw [w484705.w786239, w484705.w852908, w484705.w907265]

theorem w484705.w376178 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa14 = @_root_.w439130.v447140.v804606.w376178 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa14 _root_.w439130.v447140.v804606.w376178
  rw [w484705.w786239, w484705.w852908, w484705.w391680]

theorem w484705.w710829 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa15 = @_root_.w439130.v447140.v804606.w710829 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa15 _root_.w439130.v447140.v804606.w710829
  rw [w484705.w818331, w484705.w852908]

theorem w484705.w457337 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa16 = @_root_.w439130.v447140.v804606.w457337 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa16 _root_.w439130.v447140.v804606.w457337
  rw [w484705.w420466, w484705.w907265, w484705.w376178]

theorem w484705.w540520 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa17 = @_root_.w439130.v447140.v804606.w540520 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa17 _root_.w439130.v447140.v804606.w540520
  rw [w484705.w493496, w484705.w391680, w484705.w851471, w484705.w457337]

theorem w484705.w499053 (N q d t u : ℕ) : ∀ j : ℕ, FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18 N q d t u j = _root_.w439130.v447140.v804606.w494067 N q d t u j
  | 0 => by rw [FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18, _root_.w439130.v447140.v804606.w494067]
  | 1 => by rw [FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18, _root_.w439130.v447140.v804606.w494067, w484705.w457337]
  | j + 2 => by rw [FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18, _root_.w439130.v447140.v804606.w494067, w484705.w499053 N q d t u (j + 1), w484705.w457337, w484705.w540520]

theorem w484705.w494067 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18 = @_root_.w439130.v447140.v804606.w494067 := by
  funext N q d t u j
  exact w484705.w499053 N q d t u j

theorem w484705.w970884 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa19 = @_root_.w439130.v447140.v804606.w970884 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa19 _root_.w439130.v447140.v804606.w970884
  rw [w484705.w457337, w484705.w540520, w484705.w494067]

theorem w484705.w823957 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa20 = @_root_.w439130.v447140.v804606.w823957 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa20 _root_.w439130.v447140.v804606.w823957
  rw [w484705.w818331]

theorem w484705.w951485 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa21 = @_root_.w439130.v447140.v804606.w951485 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa21 _root_.w439130.v447140.v804606.w951485
  rw [w484705.w493496, w484705.w851471, w484705.w710829, w484705.w823957]

theorem w484705.w898457 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa22 = @_root_.w439130.v447140.v804606.w898457 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa22 _root_.w439130.v447140.v804606.w898457
  rw [w484705.w818331, w484705.w907265, w484705.w493496, w484705.w391680, w484705.w851471, w484705.w376178, w484705.w710829, w484705.w457337, w484705.w540520, w484705.w494067, w484705.w970884, w484705.w823957, w484705.w951485]

theorem w484705.w712664 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa23 = @_root_.w439130.v447140.v804606.w712664 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa23 _root_.w439130.v447140.v804606.w712664
  rw [w484705.w818331, w484705.w851471, w484705.w710829]

theorem w484705.w326709 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa24 = @_root_.w439130.v447140.v804606.w326709 := rfl

theorem w484705.w465163 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa25 = @_root_.w439130.v447140.v804606.w465163 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa25 _root_.w439130.v447140.v804606.w465163
  rw [w484705.w851471, w484705.w326709]

theorem w484705.w248940 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa26 = @_root_.w439130.v447140.v804606.w248940 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa26 _root_.w439130.v447140.v804606.w248940
  rw [w484705.w087953, w484705.w818331, w484705.w710829, w484705.w823957]

theorem w484705.w435140 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa27 = @_root_.w439130.v447140.v804606.w435140 := rfl

theorem w484705.w854341 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa28 = @_root_.w439130.v447140.v804606.w854341 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa28 _root_.w439130.v447140.v804606.w854341
  rw [w484705.w712664, w484705.w465163, w484705.w248940, w484705.w435140]

theorem w484705.w135238 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa29 = @_root_.w439130.v447140.v804606.w135238 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa29 _root_.w439130.v447140.v804606.w135238
  rw [w484705.w898457]

theorem w484705.w761581 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa30 = @_root_.w439130.v447140.v804606.w761581 := rfl

theorem w484705.w893043 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa31 = @_root_.w439130.v447140.v804606.w893043 := rfl

theorem w484705.w426207 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa32 = @_root_.w439130.v447140.v804606.w426207 := rfl

theorem w484705.w326984 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa33 = @_root_.w439130.v447140.v804606.w326984 := rfl

theorem w484705.w029046 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa34 = @_root_.w439130.v447140.v804606.w029046 := rfl

theorem w484705.w004418 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa35 = @_root_.w439130.v447140.v804606.w004418 := rfl

theorem w484705.w112560 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa36 = @_root_.w439130.v447140.v804606.w112560 := rfl

theorem w484705.w235643 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa37 = @_root_.w439130.v447140.v804606.w235643 := rfl

theorem w484705.w414760 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa38 = @_root_.w439130.v447140.v804606.w414760 := rfl

theorem w484705.w662709 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa39 = @_root_.w439130.v447140.v804606.w662709 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa39 _root_.w439130.v447140.v804606.w662709
  rw [w484705.w235643, w484705.w414760]

theorem w484705.w645805 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa40 = @_root_.w439130.v447140.v804606.w645805 := rfl

theorem w484705.w994648 : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa41 = @_root_.w439130.v447140.v804606.w994648 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa41 _root_.w439130.v447140.v804606.w994648
  rw [w484705.w858269, w484705.w949398, w484705.w854341, w484705.w135238, w484705.w761581, w484705.w893043]

theorem w484705.w131799 : @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.subspaceConstant = @_root_.w439130.v648205.w308999.w131799 := by
  delta FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.subspaceConstant _root_.w439130.v648205.w308999.w131799
  rw [w484705.w426207, w484705.w326984, w484705.w029046, w484705.w004418, w484705.w112560, w484705.w662709, w484705.w645805, w484705.w994648]

theorem w484705.w036539 : @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.sumOfTwoBounds = @_root_.w439130.v648205.w308999.w036539 := rfl

theorem w484705.termsConst : @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst = @_root_.w439130.v648205.w308999.w971689 := by
  delta FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst _root_.w439130.v648205.w308999.w971689
  rw [w484705.w131799, w484705.w036539]

theorem w484705.w690410 :
    FueterPolyaConjecture.RationalStatement _root_.w439130.v648205.w308999.w971689 = ((type_of% @w439130.v648205.w308999.w574012) ∧
      (type_of% @w439130.v648205.w308999.w106459)) :=
  rfl

theorem w484705.w118672 :
    FueterPolyaConjecture.RationalCase = ((type_of% @w439130.v648205.w308999.w574012) ∧
      (type_of% @w439130.v648205.w308999.w106459)) :=
  (congrArg FueterPolyaConjecture.RationalStatement w484705.termsConst).trans w484705.w690410

theorem w484705.w765667 : FueterPolyaConjecture.RationalCase :=
  w484705.w118672.mpr ⟨@w439130.v648205.w308999.w574012, @w439130.v648205.w308999.w106459⟩

theorem w484705.w012600 (h : FueterPolyaConjecture.IntegerStatement) : FueterPolyaConjecture.Statement :=
  ⟨h, w484705.w765667⟩
