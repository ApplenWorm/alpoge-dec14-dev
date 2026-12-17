"""Hand-curated readable names for the project-zeros spine (Phase 6A).

Scope: the top assembly and shared analytic core of the three project-zeros
statements, traced by tools/trace_spine.py with exact per-project edges:

  ExtendedRiemannHypothesisProvedB -> P.M80051 -> P.M26845 -> P.M44547 -> P.M27266
  ArtinHolomorphyProved          -> P.M13623 -> P.M26845 -> ...
  DedekindConjectureProved{C,E}  -> P.M72031 -> P.M13623 -> P.M26845 -> ...

MODULE_NAMES lists exactly those modules plus the statement-interface modules
(P.M62342, P.M05175, P.M30947, P.M58902, P.M73338) and the Deduction bridge
P.M33870 (SCOPE_MODULES).  Names are proposals read from each declaration's
statement/definition in the pinned source (source="zeros"), not recovered
originals; only anchor-sourced entries in maps/ are exact (e.g. w920300 =
ExtendedRiemannHypothesis from the Phase-1 rfl anchor).

Keying follows docs/method-and-scope.md: FULL_NAMES is keyed by full
obfuscated name because leaf ids are reused across namespaces (w740790 is
the ERH target both under w920300 and under v648205; v648205 is a namespace
here and a leaf of w439130 elsewhere).  Confidence: high = the
definition/statement determines the concept, medium = descriptive from the
statement, low = opaque or only the statement shape was read.
"""
from __future__ import annotations

SCOPE_MODULES: list[str] = [
    # ERH spine and shared analytic core
    "P.M80051", "P.M62342", "P.M26845", "P.M44547", "P.M27266",
    "P.M91195", "P.M37296", "P.M12252", "P.M84849",
    "P.M05175", "P.M30947", "P.M58902", "P.M73338",
    # Artin / Dedekind
    "P.M13623", "P.M72031",
    # Deduction bridge (defines the v648205 copy of the analytic inputs)
    "P.M33870",
    # ERH mechanism (Phase 6A-Deep): nonvanishing target, field package,
    # explicit formula, completion factors, tensor-rank argument
    "P.M87040", "P.M66326", "P.M18687", "P.M04735", "P.M20829", "P.M43707",
    "P.M13249", "P.M29208", "P.M98999", "P.M58923", "P.M33739",
    "P.M32970", "P.M84683",
]

# leaf -> (proposed leaf name, confidence, note); only verified reuse.
LEAF_NAMES: dict[str, tuple[str, str, str]] = {}

# Full-name overrides: full obfuscated name -> (proposed leaf name, confidence).
FULL_NAMES: dict[str, tuple[str, str]] = {
    # --- P.M33870: Hecke characters and the six analytic inputs ---
    "v648205.w001138": ("GRH_dirichlet", "high"),
    "v648205.w740790": ("ERH", "high"),
    "v648205.w527396": ("signOf", "high"),
    "v648205.w043154": ("HeckeChar", "high"),
    "v648205.w043154.v137734": ("isPrimitive", "high"),
    "v648205.w043154.w040367": ("LSeries", "high"),
    "v648205.w043154.v368909": ("gammaFactor", "high"),
    "v648205.w632576": ("heckeLFunctions", "high"),
    "v648205.w230043": ("dedekindFunctionalEquation", "high"),
    "v648205.w784830": ("convexityBound", "medium"),
    "v648205.w590000": ("artinHeckeReciprocity", "high"),
    "v648205.v724991": ("AnalysisInputs", "high"),
    # --- P.M62342: the three target statements ---
    "w920300.w740790": ("ERH", "high"),
    "w920300.w986402": ("ArtinHeckeFactorization", "high"),
    "w920300.w934547": ("ArtinLFunctions", "high"),
    # --- P.M80051: ERH top-level proof ---
    "w920300.w591126.w012975": ("ERH_proof", "high"),
    "w920300.w591126.w457502": ("ArtinHeckeFactorization_proof", "high"),
    "w920300.w591126.w975308": ("exists_localFactor", "medium"),
    # --- P.M05175: ERH/Hecke main theorems ---
    "w920300.w669657": ("artin_hecke_merge", "medium"),
    "w920300.w347739": ("ArtinHeckeFactorization_proof", "high"),
    "w920300.w551064": ("ERH_proof", "high"),
    # --- P.M30947: local factors for Hecke L-functions ---
    "w920300.v335278.w499763": ("exists_localFactor", "medium"),
    # --- P.M58902: auxiliary Galois input ---
    "w920300.w246187": ("galoisInput", "low"),
    # --- P.M73338: bridge between the two character encodings ---
    "v648205.v879065.w136001": ("toZeros", "medium"),
    "v648205.v879065.w828087": ("toDeduction", "medium"),
    "v648205.v879065.w797686": ("dedekindFunctionalEquation_proof", "high"),
    "v648205.v879065.w931557": ("heckeLFunctions_proof", "high"),
    "v648205.v879065.w302545": ("artinHeckeReciprocity_proof", "high"),
    # --- P.M26845: packages the field data ---
    "w883580.Field.v690086.w257672": ("fieldPackage_holds", "high"),
    "w883580.Field.v690086._root_.w883580.w578280": ("mainInput", "high"),
    # --- P.M44547: field-data inputs from the core ---
    "w883580.w569298": ("coreStatement", "medium"),
    "w883580.w211205": ("existsCurve", "medium"),
    "w883580.w658702": ("baseChangeData", "medium"),
    "w883580.w469181": ("fieldPackage_of_degree", "medium"),
    "w883580.w505422": ("fieldPackageData", "medium"),
    # --- P.M27266: core-facing statements ---
    "w357961.w530795.w480488": ("space_lub", "medium"),
    "w357961.w530795.v485645": ("space_of_randomVar", "medium"),
    "w357961.v359527.w606551": ("nonemptyCurve", "medium"),
    "w357961.w811547": ("nonemptyCurve_of", "medium"),
    # --- P.M91195: Walsh entry point ---
    "w357961.v810778.w423685": ("walshMain", "low"),
    # --- P.M37296: Walsh dichotomy ---
    "w357961.v816579.w067338": ("hadamard_bound", "medium"),
    "w357961.v816579.w457423": ("not_summable_of_not_walsh", "low"),
    "w357961.v816579.w673479": ("not_continuous_of_not_walsh", "low"),
    "w357961.v816579.w091369": ("existence_of_not_walsh", "low"),
    "w357961.v816579.w761452": ("contradiction_of_not_walsh", "low"),
    # --- P.M12252: Walsh sampling ---
    "w357961.v816579.w376074": ("exists_walshCover", "medium"),
    "w357961.v816579.w968489": ("walsh_equivariant_bound", "low"),
    "w357961.v816579.w961139": ("exp_neg_le", "high"),
    "w357961.v816579.w010755": ("walshSampling_bound", "low"),
    "w357961.v816579.w454032": ("exists_doubling", "low"),
    "w357961.v816579.w637297": ("contradiction_of_not_w219943", "low"),
    # --- P.M84849: Walsh/Hadamard combinatorics ---
    "w357961.v816579.w261637.w523780": ("walsh_sum_eq", "medium"),
    "w357961.v816579.w261637.v523684": ("walsh_variance_le", "medium"),
    "w357961.v816579.w261637.w102349": ("walsh_min_le", "medium"),
    "w357961.v816579.w261637.w657485": ("walsh_cover_bound", "medium"),
    "w357961.v816579.w261637.w376074": ("exists_walshCover", "medium"),
    # --- P.M13623: Artin ---
    "w920300.v556251.w750324": ("artinReciprocity", "medium"),
    "w920300.v556251.w640480": ("ArtinLFunctions_proof", "high"),
    "w920300.v556251.w562178": ("ArtinHolomorphy_proof", "high"),
    # --- P.M72031: Dedekind ---
    "w920300.w696083.w715011": ("dedekindZetaHolomorphic", "medium"),
    "w920300.w696083.w353361": ("dedekindFunctionalEquation", "medium"),
    # --- Phase 6A-Deep: nonvanishing target (P.M87040) ---
    "w883580.w937773": ("nonvanishingOn", "high"),
    "w883580.w697485": ("nonvanishingHalf", "high"),
    # --- field package (P.M66326, P.M18687) ---
    "w883580.Field.v690086.w568843": ("fieldPackage", "high"),
    "w883580.Field.v690086.w135404": ("heightDatumExists", "medium"),
    "w883580.Field.v690086.w991270": ("heightDatumExists_of_fieldPackage", "medium"),
    "w883580.w771794": ("fieldPackageBase", "high"),
    "w883580.w029978": ("nonempty_of_fieldPackageBase", "medium"),
    # --- height data and prime weights (P.M04735) ---
    "w883580.w356041": ("wittBounds", "medium"),
    "w883580.w062931": ("heightBound", "low"),
    "w883580.w230002": ("sup_distrib", "high"),
    "w883580.v036057": ("indicatorOf", "medium"),
    "w883580.w849085": ("IsStepFunction", "medium"),
    "w883580.v108763": ("intervalIndicator", "high"),
    "w883580.w255659": ("wittSum", "medium"),
    "w883580.v068534": ("geometricSum", "medium"),
    "w883580.w239044": ("approxBy", "medium"),
    "w883580.w791921": ("primesUpTo", "high"),
    "w883580.w139362": ("primesIn", "high"),
    "w883580.w992336": ("smallBadWeight", "medium"),
    "w883580.w710744": ("singleWeight", "high"),
    "w883580.v052466": ("PrimeWeights", "high"),
    "w883580.v052466.v804745": ("inInterval", "high"),
    "w883580.v052466.v820467": ("inDyadicRange", "high"),
    "w883580.v052466.w953472": ("smallBadMass", "medium"),
    "w883580.w178017": ("HeightDatum", "high"),
    "w883580.w178017.v439092": ("wittEval", "medium"),
    "w883580.w178017.w173384": ("digitEval", "medium"),
    "w883580.w178017.v090508": ("isApproximated", "medium"),
    "w883580.w178017.w851305": ("isApproxWitt", "low"),
    "w883580.w178017.w223076": ("Approximation", "medium"),
    # --- curve existence and base change (P.M20829, P.M43707) ---
    "w883580.w579531": ("existsCurveWithBaseChange", "high"),
    "w883580.Field.w217933": ("baseChange", "high"),
    # --- zero-free region (P.M13249) ---
    "w883580.Field.v690086.w528948": ("zeroFreeRegion", "medium"),
    "w883580.Field.v690086.w442776": ("nonvanishingHalf_of_fieldPackage", "high"),
    # --- explicit formula (P.M29208) ---
    "w883580.w909312": ("IsPrimeWeights", "medium"),
    "w883580.w812585": ("denseInPrimes", "medium"),
    "w883580.w238839": ("primeSumBound", "medium"),
    "w883580.w536640": ("explicitFormulaBound", "medium"),
    "w883580.w509079": ("primesOverCard", "high"),
    "w883580.w761053": ("frobeniusWeight", "high"),
    "w883580.w844987": ("splitPrimes", "high"),
    "w883580.w006301": ("vonMangoldtSum", "high"),
    "w883580.w788793": ("primeIntegral", "medium"),
    "w883580.w356871": ("smoothingKernel", "medium"),
    # --- transfers and assembly (P.M98999, P.M58923) ---
    "w883580.w979540": ("primeSumBound_of_explicitFormula", "high"),
    "w883580.w085564": ("nonvanishingHalf_of_primeSumBounds", "high"),
    # --- completion factors and the ERH deduction (P.M33739) ---
    "w920300.w930170.w058724.w315215": ("disc_ne_zero", "high"),
    "w920300.w930170.w058724.w470266": ("completionFactor", "high"),
    "w920300.w930170.w058724.w989352": ("differentiable_completionFactor", "high"),
    "w920300.w930170.w058724.w180505": ("completionFactor_zero", "high"),
    "w920300.w930170.w058724.w688789": ("GammaC_ne_zero", "high"),
    "w920300.w930170.w058724.w271190": ("completionFactor_ne_zero", "high"),
    "w920300.w930170.w012975": ("ERH_of_inputs", "high"),
    # --- tensor-rank argument (P.M32970, P.M84683) ---
    "w357961.w747749": ("rectangleIndicator", "high"),
    "w357961.w737099": ("TensorNet", "medium"),
    "w357961.w737099.v080867": ("eval", "medium"),
    "w357961.w746401": ("TensorApprox", "medium"),
    "w357961.w026558": ("tensorRankBound", "medium"),
    "w357961.w856709": ("tensorRankBoundHalf", "medium"),
    "w357961.w746401.w765033": ("scale", "high"),
    "w357961.w856709.v905047": ("tensorRankBound_of_half", "high"),
    "w357961.w854259": ("exp_neg_le", "high"),
    "w357961.w404808": ("tensorApprox_bound", "medium"),
    "w357961.w026558.w481863": ("tensorRankBound_apply", "medium"),
    "w357961.v816579.w630478": ("testMajorant", "medium"),
    "w357961.v816579.w858609": ("tensorRank_aux", "low"),
    "w357961.v816579.w928156": ("w499401_of_not_majorant", "low"),
    # CORE_BATCH_NEXT
}

# Obfuscated namespace path -> (readable path, confidence).
NAMESPACE_NAMES: dict[str, tuple[str, str]] = {
    "w920300.w591126": ("ExtendedRiemannHypothesis.ERH", "medium"),
    "w920300.v556251": ("ExtendedRiemannHypothesis.Artin", "medium"),
    "w920300.w696083": ("ExtendedRiemannHypothesis.Dedekind", "medium"),
    "w920300.v335278": ("ExtendedRiemannHypothesis.Hecke", "low"),
    "w883580": ("FieldExt", "low"),
    "w883580.Field": ("FieldExt.Field", "low"),
    "w883580.Field.v690086": ("FieldExt.Field.Main", "medium"),
    "w357961.w530795": ("Core.Random.Space", "low"),
    "w357961.v359527": ("Core.Random.SIntegral", "medium"),
    "w357961.v816579": ("Core.Random.Cover", "low"),
    "w357961.v816579.w261637": ("Core.Random.Cover.Walsh", "medium"),
    "v648205": ("Deduction", "low"),
    "v648205.v879065": ("Deduction.Bridge", "low"),
    "v648205.w043154": ("Deduction.HeckeChar", "high"),
    "w920300.w930170": ("ExtendedRiemannHypothesis.Zeta", "medium"),
    "w920300.w930170.w058724": ("ExtendedRiemannHypothesis.Zeta.Completion", "medium"),
    "w883580.v052466": ("FieldExt.PrimeWeights", "high"),
    "w883580.w178017": ("FieldExt.HeightDatum", "high"),
    "w883580.w178017.w223076": ("FieldExt.HeightDatum.Approximation", "medium"),
    "w357961.w724855": ("Core.Majorant", "medium"),
    "w357961.w737099": ("Core.TensorRank.TensorNet", "medium"),
    "w357961.w746401": ("Core.TensorRank.TensorApprox", "medium"),
    # NS_BATCH_NEXT
}

# Module -> (readable module path, one-line summary, confidence).
MODULE_NAMES: dict[str, tuple[str, str, str]] = {
    "P.M33870": ("Deduction.HeckeChar.Defs", "Hecke characters, their L-series and gamma factors, and the six analytic inputs (GRH-Dirichlet, ERH, Dedekind functional equation, Hecke L-functions, convexity, Artin-Hecke reciprocity)", "high"),
    "P.M62342": ("ExtendedRiemannHypothesis.Statements", "the three target Props: ERH (w740790), Artin-Hecke factorization (w986402), Artin L-function holomorphy (w934547)", "high"),
    "P.M80051": ("ExtendedRiemannHypothesis.ERH.Proof", "ERH, Artin-Hecke factorization and local-factor existence from the shared field package", "high"),
    "P.M05175": ("ExtendedRiemannHypothesis.ERH.Main", "main ERH and Artin-Hecke proofs (w551064, w347739) combining the Deduction and Field inputs", "high"),
    "P.M30947": ("ExtendedRiemannHypothesis.Hecke.Local", "existence of local Euler factors for Hecke L-functions", "medium"),
    "P.M58902": ("ExtendedRiemannHypothesis.ERH.Aux", "auxiliary Galois input w550716", "low"),
    "P.M73338": ("Deduction.Bridge.Impl", "converts between the Deduction (v648205) and ExtendedRiemannHypothesis (w920300) character encodings and transports the analytic proofs", "high"),
    "P.M26845": ("FieldExt.Main", "packages the arithmetic/degree/base-change field data (w568843) and the main input w697485", "high"),
    "P.M44547": ("FieldExt.Inputs", "proves the field-data components from core statements (curve existence, base change, degree bound)", "medium"),
    "P.M27266": ("Core.Random.Inputs", "core-facing probability/measure statements (space LUB, nonempty curve) used by the field-data proof", "medium"),
    "P.M91195": ("Core.Random.Walsh.Entry", "entry point of the Walsh covering argument (w026558)", "low"),
    "P.M37296": ("Core.Random.Walsh.Dichotomy", "Walsh dichotomy: failure of w026558 implies failure of the covering bounds", "low"),
    "P.M12252": ("Core.Random.Walsh.Sampling", "Walsh sampling estimates and the doubling argument", "low"),
    "P.M84849": ("Core.Random.Walsh.Hadamard", "Walsh-Hadamard combinatorial bounds on cube subsets", "medium"),
    "P.M13623": ("ExtendedRiemannHypothesis.Artin.Proof", "Artin reciprocity, Artin L-functions and Artin holomorphy from the field package", "high"),
    "P.M72031": ("ExtendedRiemannHypothesis.Dedekind.Proof", "holomorphy and functional equation of the Dedekind zeta function", "medium"),
    "P.M87040": ("FieldExt.Nonvanishing", "the nonvanishing target w697485: completed zeta differentiable and nonzero on Re > 1/2", "high"),
    "P.M66326": ("FieldExt.Package", "the field package w568843 (arith/degree/height/witt/baseChange) and its consequence: existence of height data w135404", "high"),
    "P.M18687": ("FieldExt.PackageBase", "the field package without base change and the nonempty height datum it yields", "medium"),
    "P.M04735": ("FieldExt.HeightDatum", "height data: prime weights, step functions, Witt sums, approximation structures, and the w178017 bundle", "high"),
    "P.M20829": ("FieldExt.CurveExistence", "existence of the curve A with the arithmetic and Frobenius compatibility properties", "high"),
    "P.M43707": ("FieldExt.BaseChange", "the base-change field of the package from the degree field", "medium"),
    "P.M13249": ("FieldExt.ZeroFreeRegion", "zero-free region from height data and the assembly into nonvanishing on Re > 1/2", "medium"),
    "P.M29208": ("FieldExt.ExplicitFormula", "weights from Frobenius densities, the explicit-formula prime-sum bounds, and the smoothing kernel", "medium"),
    "P.M98999": ("FieldExt.ExplicitFormula.Transfer", "transfer of the explicit-formula bound to the smoothed prime-sum form", "high"),
    "P.M58923": ("FieldExt.Nonvanishing.FromBounds", "nonvanishing on Re > 1/2 from prime-sum bounds over all Galois fields", "high"),
    "P.M33739": ("ExtendedRiemannHypothesis.Zeta.ERH", "completion factors and the classical deduction: functional equation + nonvanishing on Re > 1/2 imply ERH", "high"),
    "P.M32970": ("Core.TensorRank.Defs", "tensor-network approximation of the rectangle indicator and the tensor-rank lower-bound statements w026558/w856709", "medium"),
    "P.M84683": ("Core.TensorRank.Bounds", "majorant structure and the Hadamard-analytic estimates proving the tensor-rank lower bound", "medium"),
    # MOD_BATCH_NEXT
}
