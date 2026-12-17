"""Hand-curated readable names for the project-12 (FourTermEquation) spine.

Scope: the top assembly and milestone modules of the proof spine traced by
tools/trace_spine.py from Statements/FourTermEquationProvedA.lean:

  Statements/FourTermEquationProvedA.lean -> P.M20912 -> its direct imports
  -> the boundary modules touching Core (w357961), Corollaries (w387988)
  and Q/.

MODULE_NAMES lists exactly those modules (SCOPE_MODULES).  Names are
proposals read from each declaration's statement/definition in the pinned
source (source="p12"); they are NOT recovered originals.  Only anchor-sourced
entries in maps/ are exact (e.g. w493557 = HeightLe, w356692 = OffLines from
Statements/FourTermEquationProvedA.lean).

Keying follows docs/method-and-scope.md: FULL_NAMES is keyed by full
obfuscated name (leaf ids are reused across namespaces, so context-specific
entries win over any leaf table).  Confidence: high = the
definition/statement determines the concept, medium = descriptive from the
statement, low = opaque or only the statement shape was read.
"""
from __future__ import annotations

SCOPE_MODULES: list[str] = [
    "P.M20795", "P.M85440", "P.M20912", "P.M08018", "P.M71664",
    "P.M02276", "P.M84640", "P.M07758", "P.M25981",
]

# leaf -> (proposed leaf name, confidence, note); only verified reuse.
LEAF_NAMES: dict[str, tuple[str, str, str]] = {}

# Full-name overrides: full obfuscated name -> (proposed leaf name, confidence).
FULL_NAMES: dict[str, tuple[str, str]] = {
    # --- P.M20795: PlaneOctic objects and statement definitions ---
    "w439130.w242815.w324735": ("quarticForm", "high"),
    "w439130.w242815.w016495": ("fourTermInvariant", "high"),
    "w439130.w242815.v137121": ("cyclicSwap", "high"),
    "w439130.w242815.w978455": ("isDegenerate", "medium"),
    "w439130.w242815.w686491": ("ellipticCurve", "high"),
    "w439130.w242815.v477196": ("pointToTuple", "medium"),
    "w439130.w242815.w446596": ("fourTermClassification", "high"),
    "w439130.w242815.v405209": ("exists_separatingPolynomial", "medium"),
    "w439130.w242815.w603879": ("componentIrreducible", "medium"),
    "w439130.w242815.v359527": ("isSIntegralUnit", "medium"),
    "w439130.w242815.v605873": ("heightBoundOnSolutions", "medium"),
    "w439130.w242815.w944804": ("sIntegralPointsInfiniteIff", "medium"),
    "w439130.w242815.w711115": ("superellipticPointsFinite", "medium"),
    "w439130.w242815.w493557": ("HeightLe", "medium"),
    "w439130.w242815.w356692": ("OffLines", "medium"),
    "w439130.w242815.w345138": ("hasTranscendentalRatio", "high"),
    "w439130.w242815.v439092": ("projectiveVanishing", "medium"),
    "w439130.w242815.w063157": ("solutionCurves", "medium"),
    "w439130.w242815.w124057": ("isDiagonalPair", "high"),
    "w439130.w242815.w479730": ("onQuadric", "medium"),
    "w439130.w242815.v094498": ("diagonalComponents", "medium"),
    "w439130.w242815.w018971": ("exceptionalComponents", "medium"),
    "w439130.w242815.w691468": ("solutionCurvesClassification", "medium"),
    "w439130.w242815.w624524": ("componentCardinalities", "medium"),
    # --- P.M85440: the Prop inventory proved by project-12 ---
    "w439130.w242815.w487288": ("heightDichotomy", "high"),
    "w439130.w242815.v810778": ("heightBoundGeneralPosition", "high"),
    "w439130.w242815.w135607": ("curveCountBound", "medium"),
    "w439130.w242815.w189391": ("kaehlerFiniteDimensional", "medium"),
    "w439130.w242815.w014167": ("degenerateOfAlgebraic", "medium"),
    "w439130.w242815.w465779": ("algebraicOfDegenerateSumZero", "medium"),
    "w439130.w242815.w565876": ("classificationImpliesAlgebraic", "medium"),
    "w439130.w242815.v633830": ("exceptionalTupleFinite", "medium"),
    "w439130.w242815.w631774": ("exceptionalTupleFiniteOfClassification", "medium"),
    "w439130.w242815.w603119": ("heightBoundOnSolutionsOf", "medium"),
    "w439130.w242815.w211238": ("sIntegralPointsInfiniteIffOf", "medium"),
    "w439130.w242815.w575965": ("superellipticFiniteOf", "medium"),
    "w439130.w242815.w863832": ("offLinesOfGeneralPosition", "high"),
    "w439130.w242815.v748001": ("existsRoot", "medium"),
    "w439130.w242815.w030404": ("componentIrreducibleOf", "medium"),
    "w439130.w242815.w062329": ("eighthPowerDegenerate", "medium"),
    "w439130.w242815.w001466": ("eighthPowerDegenerateOfKeyIneq", "medium"),
    "w439130.w242815.w042021": ("eighthPowerDegenerateAllFields", "medium"),
    "w439130.w242815.w424799": ("eighthPowerDegenerateOfInputs", "medium"),
    "w439130.w242815.w060531": ("exponentTwoBound", "medium"),
    "w439130.w242815.w760080": ("exponentTwoBoundOf", "medium"),
    "w439130.w242815.w258757": ("powerSumRigidity", "medium"),
    "w439130.w242815.w500461": ("powerSumRigidityOf", "medium"),
    "w439130.w242815.v645707": ("eighthPowerComponents", "medium"),
    "w439130.w242815.w268449": ("diagonalCurveIdeal", "medium"),
    "w439130.w242815.w979801": ("exceptionalCurveIdeal", "medium"),
    "w439130.w242815.w863305": ("exceptionalCurveExists", "medium"),
    "w439130.w242815.w798144": ("exceptionalCurveExistsOf", "medium"),
    "w439130.w242815.w454583": ("classificationAssembly", "medium"),
    # --- P.M20912: top-level assembly ---
    "w439130.w242815.w381091": ("fourTermClassification_base", "high"),
    "w439130.w242815.w428773": ("heightBoundOnSolutions_holds", "high"),
    "w439130.w242815.w094090": ("sIntegralPointsInfiniteIff_holds", "high"),
    "w439130.w242815.w781811": ("superellipticPointsFinite_holds", "high"),
    "w439130.w242815.w646867": ("offLines_holds", "high"),
    "w439130.w242815.w265778": ("classification_and_cardinalities_holds", "high"),
    # --- P.M71664: boundary harness (Core/Corollaries inputs) ---
    "w439130.w242815.w982453": ("heightDichotomy_holds", "high"),
    "w439130.w242815.v211985": ("heightBoundGeneralPosition_holds", "high"),
    "w439130.w242815.w251863": ("uniformCurveBound_holds", "medium"),
    "w439130.w242815.w715048": ("kaehlerFiniteDimensional_holds", "medium"),
    # --- P.M02276: height computations for the curve family ---
    "w439130.v817492.v473267": ("logHeight_add_le", "high"),
    "w439130.v817492.w495199": ("logHeight_natCast_le", "high"),
    "w439130.v817492.w353605": ("logHeight_ofNat_le", "high"),
    "w439130.v817492.w072318": ("logHeight_le_of_quadratic", "medium"),
    "w439130.v817492.w019388": ("logHeight_fin4_le", "high"),
    "w439130.v817492.w918537": ("logHeight_coord_le", "medium"),
    "w439130.v817492.w438168": ("logHeight_of_curvePair_le", "medium"),
    "w439130.v817492.w020287": ("logHeight_of_curvePair_le_of_eighth", "medium"),
    "w439130.v817492.w046142": ("count_ramification_le", "medium"),
    "w439130.v817492.w443447": ("height_le_of_gcd", "medium"),
    "w439130.v817492.w920736": ("heightBound_of_SIntegral", "medium"),
    "w439130.v817492.w785177": ("logHeight_pow_le", "medium"),
    "w439130.v817492.w973136": ("heightBound_of_generalPosition", "high"),
    # --- P.M84640: Ackermann bookkeeping and the height dichotomy ---
    "w439130.v817492.w545194": ("sum_eq_zero_of_algebraic", "medium"),
    "w439130.v817492.w486558": ("ackBound", "medium"),
    "w439130.v817492.w234420": ("ackBound_le_ack", "medium"),
    "w439130.v817492.w858886": ("ackChain_good", "low"),
    "w439130.v817492.w703992": ("ackChain_spec", "low"),
    "w439130.v817492.w124849": ("ackChain_eval", "low"),
    "w439130.v817492.w964264": ("ackChain_stmt", "low"),
    "w439130.v817492.w287530": ("ackChain_bound", "low"),
    "w439130.v817492.w230105": ("heightDichotomy", "high"),
    "w439130.v817492.w593747": ("fieldStatement", "low"),
    "w439130.v817492.w380759": ("heightBound_or_algebraic", "medium"),
    "w439130.v817492.w687919": ("solutionSet_finite", "medium"),
    "w439130.v817492.w966119": ("heightBound_normalized", "medium"),
    "w439130.v817492.v315885": ("pow_le_of_le_mul_pow", "high"),
    "w439130.v817492.w601674": ("gcd_natAbs_le", "medium"),
    "w439130.v817492.w816820": ("gcd_prod_natAbs_le", "medium"),
    # --- P.M07758: p-adic model/geometry statements ---
    "w439130.v817492.w974215": ("uniformCurveBound_of_curves", "medium"),
    "w439130.v817492.w213923": ("curveGeometryBound", "low"),
    "w439130.v817492.w961102": ("exists_germ_of_approximation", "low"),
    "w439130.v817492.w869396": ("exists_basis_of_normLeOne", "low"),
    "w439130.v817492.w901346": ("exists_basis_of_normGtOne", "low"),
    "w439130.v817492.v807956": ("loc", "medium"),
    "w439130.v817492.w672876": ("residueSet", "low"),
    "w439130.v817492.w601307": ("exists_goodBasis", "low"),
    "w439130.v817492.w316019": ("padicBaseStatement", "low"),
    "w439130.v817492.w534674": ("exists_goodReduction", "low"),
    "w439130.v817492.w204912": ("classification", "high"),
    "w439130.v817492.w171888": ("algebraic_of_powerSum", "medium"),
    # --- P.M25981: approximation conditions for curve families ---
    "w357961.w080701._root_.w439130.v113175.w647204": ("exists_approx_point", "low"),
    "w357961.w080701._root_.w439130.v113175.v033979": ("exists_approx_point_pow3", "low"),
    "w357961.w080701._root_.w439130.v113175.v599322": ("exists_approx_point_pow4", "low"),
    "w357961.w080701._root_.w439130.v113175.v817492": ("exists_approx_point_family", "low"),
    "w357961.w080701._root_.w439130.v113175.w018435": ("exists_approx_point_bounded", "low"),
    "w439130.w242815.w502001.w221717": ("logHeight_tuple_le", "high"),
    "w439130.w242815.w502001.w730496": ("ack_ineq", "high"),
    "w439130.w242815.w502001.w038978": ("count_le_add_of_subset", "high"),
    "w439130.w242815.w502001.w694172": ("ramifiedSet_finite", "high"),
    "w439130.w242815.w502001.w647961": ("count_ramified_two_le", "high"),
    "w439130.w242815.w502001.w157214": ("logHeight_le_comp", "high"),
    "w439130.w242815.w502001.w814917": ("generalPosition_of_three_terms", "high"),
    "w439130.w242815.w502001.w369367": ("logHeight_inv_tuple_le", "high"),
    "w439130.w242815.w502001.v537254": ("heightLe_of_three_cover", "high"),
    "w439130.w242815.w502001.v918387": ("heightLe_of_three_terms", "high"),
    "w439130.w242815.w502001": ("offLines_of_generalPosition", "high"),
    # CORE_BATCH_NEXT
}

# Obfuscated namespace path -> (readable path, confidence).
NAMESPACE_NAMES: dict[str, tuple[str, str]] = {
    "w439130.w242815": ("Arithmetic.PlaneOctic", "medium"),
    "w439130.v817492": ("Arithmetic.CurveFamily", "low"),
    "w357961.w080701._root_": ("Core.Random.Root", "medium"),
    "w357961.w080701._root_.w439130": ("Core.Random.Root.Arithmetic", "medium"),
    "w357961.w080701._root_.w439130.v113175": ("Core.Random.Root.Arithmetic.Curves", "medium"),
    "w439130.w242815.w502001": ("Arithmetic.PlaneOctic.OffLinesAux", "high"),
    # NS_BATCH_NEXT
}

# Module -> (readable module path, one-line summary, confidence).
MODULE_NAMES: dict[str, tuple[str, str, str]] = {
    "P.M20795": ("Arithmetic.PlaneOctic.Defs", "Plane-octic objects (quartic invariant, elliptic-curve model, component sets) and the statement definitions of the FourTermEquation project", "high"),
    "P.M85440": ("Arithmetic.PlaneOctic.Props", "the Prop inventory proved by the project: height dichotomy, general-position bound, classification of 8th-power components and the assembly implications", "high"),
    "P.M20912": ("Arithmetic.PlaneOctic.Assembly", "top-level assembly: proves the main Props from the project's milestone modules (final theorem w646867 : OffLines)", "high"),
    "P.M08018": ("Arithmetic.PlaneOctic.OffLines", "proof of OffLines (w502001) from the general-position bound, by a 4-term/3-term case split", "high"),
    "P.M71664": ("Arithmetic.PlaneOctic.Inputs", "boundary harness: feeds the Corollaries/Core results into the PlaneOctic Props (v211985 : heightBoundGeneralPosition from w973136)", "high"),
    "P.M02276": ("Arithmetic.CurveFamily.HeightBounds", "height estimates for curve-family arguments: logHeight arithmetic, ramification counting, the general-position height bound w973136", "medium"),
    "P.M84640": ("Arithmetic.CurveFamily.Ackermann", "Ackermann bookkeeping for the height constants and the height dichotomy w230105 (algebraic or height-bounded)", "medium"),
    "P.M07758": ("Arithmetic.CurveFamily.PadicModels", "p-adic model/geometry statements exported upward (germs, bases, reductions, classification)", "low"),
    "P.M25981": ("Arithmetic.CurveFamily.ApproxConditions", "eventual approximation conditions for curve families (points with rational range/height), declared under a re-rooted namespace", "low"),
    # MOD_BATCH_NEXT
}
