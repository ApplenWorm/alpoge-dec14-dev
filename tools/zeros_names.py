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
    "w883580.Field.v690086.w257672": ("fieldPackage", "high"),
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
    # MOD_BATCH_NEXT
}
