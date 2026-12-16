# Q/ overview — the 62-file foundational layer

Phase 2 of `DEOBF_PLAN.md`. Scope: every `.lean` file under `Q/` in every project
(62 modules; 35 of them also in `project-zeros`), in topological order of the Q-internal
import graph (canonical-variant layers 0–16; see `index/q_modules.tsv`).
All 1,298 declarations across both Q content variants are named in `maps/`:
572 majority-variant obfuscated-leaf declarations (539 leaves) plus the alternate
variant's private helpers, with 0 missing and 0 full-name collisions
(`index/q_curation.md`, `tools/q_names.py`). Declarations whose leaf was already
readable in the source (80 majority-variant; e.g. `Cone`, `ev`, `shift`, `Lift`,
`Spec`, `Base`, `Val`, `cat`) need no renaming and are listed by their source names below.

Naming honesty: readable names here are **proposals inferred from each definition or
statement**, not recovered originals. Confidence per symbol is in `maps/symbols.json`
(`exact` only for the already-readable leaves and the `Comp`/`W` namespaces;
`high` when the definition/statement determines the concept; `medium` for descriptive
theorem names; `low` for opaque predicates). Namespace and module readable paths are
invented descriptive names (root paths `Kernel`, `Witt`, `Metric`, `Perm`, `FinField`,
`Sat` are guesses at grouping, marked `medium`/`low` in `maps/namespaces.json`).
Two content variants exist (see `docs/method-and-scope.md`): a majority text
(project-01…13) and an alternate proof text (project-zilber-pink, and project-zeros
where present) with identical declarations except 23 extra private helpers, all named.

## The five clusters

Q is not one theory: it is five interlocking toolkits, cross-importing at the top
layers. In dependency order (leaves first):

### 1. Kernel / Cone / seminorms — namespace `w552359` (proposed `Kernel`)

Files: M15940, M19235, M38425, M29380, M51274, M38184, M67946, M79276, M49307,
M15507, M09019, M04940, M11302 (Base), M87013 (Sort, see cluster 4).

- `Cube n := Fin n → ZMod 2` (leaf `v188849`, abbrev) is the hypercube; `walsh`
  (`w049739`) is its character matrix `(-1)^(x·y)` over any field, with
  bicharacter/orthogonality lemmas (M79276, M15507: orthogonality, Fourier expansion
  `fourier_expansion`, a shift-existence bound `exists_shifts_bound`).
- `ind p := if p then 1 else 0` (`v777704`, also the same leaf in `Comp` over `ZMod 2`).
- `subord S T` (`v949032`): `∃ A : V → X → Y → K, ∀ x, S x = ∑ y, (∏ v, A v (x v) (y v)) * T y`
  — S is obtained from T by local (per-coordinate) operations. Bundled version has scoped
  notation `≼` on `Bundle K V` (`w662671`: a type `X` with `[Fintype X]` and a kernel
  `f : (V → X) → K`; constructor `mkBundle`/`w482155`; `pairProd` `w595371` is the bundle
  multiplication). API: `trans`, `refl` (`v419109`), `sub'`/`move`/`push`, factor forms.
- `Subadditive ψ` (`v100803`): monotone for `≼`, subadditive, zero on 0.
  `Multiplicative φ` (`w467740`) extends it with `φ 1 = 1` and `φ (S * T) = φ S * φ T`.
  The set of Subadditive ψ is a `Cone`; a Cone can be cut down by any family of ratio
  inequalities (`subcone`, `v036057`), ε-approximate inequalities exactified by an
  ultrafilter limit (`exists_exact`, `v054060`), and every slice element has a
  multiplicative refinement up to the inequalities (`v100803.v657442` in M38425,
  via Cone's `exists_multiplicative` `v490912`).
- `Cone c C` (M19235, readable name `Cone`): a closed cone of functions `M → ℝ`
  (add, nonneg scale, right-translation `tr`, commutation/one laws, and the bound field
  `w236842` → proposed `bound`: `0 ≤ f U ∧ f U ≤ c U * f 1`). The slice `{f ∈ C | f 1 = 1}`
  is compact (`compactSlice`); a dichotomy lemma (`le_or_ge`, `w768470`) feeds the
  multiplicative-refinement theorem.
- Log-distances from a Multiplicative φ: `g φ u v w := log₂ φ (eqIndTriple-indicator on Bool)`
  and `d φ u v := g φ u v v` (both already readable as `g`, `d`). `eqInd` (`v482476`) is the
  indicator that an assignment is constant on a finset `Q`; `eqLog` (`w648733`) is its
  log₂ φ-value. Key identities: `eqLog_pair` (`{u,v} ↦ d`), `eqLog_triple` (`{u,v,w} ↦ g`),
  `card_pow_eqLog`, and the quadruple condition `quadCond` (`w345583`, M04940): for
  `d φ` there is a weight `l` with two max-branches bounding `l * d a c + m * d b e`.
  This is the same inequality that appears as a field of `MetricLike` in cluster 3.
- `ν' T U` (readable, M09019): the least `J` such that `U.f` is a sum of `J` kernels each
  subordinate to `T` (`sumOf`, `w557501`); it is itself Subadditive
  (`nu'_subadditive`), and domination by all Multiplicative φ implies a bound `J ≤ 2^m`
  after `prodPow` (`bound_exists`, `v757872`).
- Extension: `up`/`push` (readable, M49307) move kernels along index maps; a Multiplicative
  φ extends to a larger index type (`extend`, `w467740.w392675`) with averaged `d`.
- `Base K Y` (readable, M11302): distances of the form `s * d φ (f x) (f y)` for
  Multiplicative φ — the seed set whose closure becomes `Spec` in cluster 3.
  `extendGeodesic` (`Base.v609327`) adjoins geodesic points `(x,y,r)` with ε-error.

### 2. Witt-vector polynomial elimination — namespace `w548559` (proposed `Witt`)

Files: M94296, M32042, M36501, M15210, M18194, M19258, M49862, M90070, M56470,
M07981, M11001, M28248, M28478, M31110, M38002, M56457, M54146, M54411, M57844,
M97701, M28486, M43683, M63624, M77866, M63779, M85062, M62093. This is the largest
cluster and the Q interface most used directly by P (M31110 alone has 50 direct P importers).

Core objects (M32042 unless noted):

- `Filtration S` (`w560912`): `F : ℤ → AddSubgroup S`, `(1) ∈ F 0`, graded multiplication.
  Field names are already readable (`F`, `one`, `mul`).
- Weight predicates on `MvPolynomial σ R`: `wtDegLE w N P` (`w821299`):
  all support weights `≤ N`; `wtDegGE w s P` (`w423888`): all `≥ s`. Full closure API in
  M18194 (mono/C/add/neg/smul/sum/mul/prod, divisor forms over a domain),
  `wtd` = `weightedTotalDegree` (Mathlib) identifies wtDegLE with `wtd P ≤ N` (`w738450`),
  and `homogenize` (`v246913`, M18194) `X v ↦ C (X v) * X^(w v)` whose coefficients are the
  weighted homogeneous components; wtDegGE iff `X^s ∣ homogenize P` (`w290946`).
- `mvFiltration` (`w178168`, M18194) and `polyFiltration` (`w757011`, M28248) are the
  Filtrations on `MvPolynomial σ R` and on `(MvPolynomial σ R)[X]` from an integer weight;
  `boundedFiltration` (`w844877`, M28486) is the constant filtration from
  `supported {v | v.2 ≤ m}`; `homogeneousFiltration` (`w011382`, M63624) is the exact-weight
  filtration. `aeval_mem` (`w560912.w380315`) is the workhorse: graded substitutions land
  in the right grade.
- Variables are indexed by `V n := Fin n × ℕ` (readable `V`), i.e. Witt components
  `X (i,j)`. Six weight functions (all in M32042): `powWt` `p^j`, `powWtComp` (component i),
  `poleWt` (component i0, j≠0), `singleWt` (indicator of (i,0)), `succPowWt` `(j+1)p^j`,
  `mulPowWt` (`1` at j=0 else `j·p^j`), and `rankFn` (`w184331`) `(i,j) ↦ j*n+i`, used as
  the rank `rk` below.
- Witt-vector membership predicates for a Filtration Φ: `memI Φ γ m a` (`w265716`):
  `∀ j ≤ m, a.coeff j ∈ Φ.F (γ * p^j)`; `memR Φ γ m a` (`w790130`):
  `∀ j ≤ m, a.coeff j ∈ Φ.F ((γ+j) * p^j)`. (The names `memI`/`memR` are inferred from the
  readable transfer lemmas `toR`/`toI` in M54411.) Closure API in M31110/M54411:
  zero/one/add/neg/mul/pow/sum, teichmuller membership, matrix action `matAct`
  (`v089970`: `B.mulVec z` over Witt vectors via `baseChange` `w220534`), and
  truncation-agreement transfer. Supporting Witt constructions: `varWitt`
  (`w548559.w317477`, `mk fun j => X (i,j)`), `wittOneSeq` (`w261492`),
  `wittMonomial` (`w667821`), `coeffScale` (`v401834`, M31110:
  `mk fun j => x^(p^j) * a.coeff j`, proved equal to `teichmuller x * a` in general),
  basis vectors `vTeich p i x` (`w326395`, M54411: `V^i (teich x)`), graded subrings
  `filSubring`/`liftSubring` and the shifted Witt lift `shiftWitt` (M31110).
- Evaluation: `ev k z : MvPolynomial (V n) k →ₐ[k] S` (readable `ev`, M32042) evaluates at
  Witt coefficients `(z v.1).coeff v.2`; `trans z` (readable) is `ev` at
  `baseChange (z i) + varWitt i`; `shift i` (readable) is `ev` into `(MvPolynomial)[X]`
  at `C-map(varWitt) + (if i' = i then teich X else 0)`. Compatibility under ring maps is
  M97701; `derivOfShift` (`w107538`, M63624) is the derivation `P ↦ (shift i P).coeff 1`.
- Abstract systems (M32042, section Abstract): `rankLower rk τ` (`w279396`):
  `τ (X v) − X v` supported on lower ranks; `SubstSystem w rk T` (`w633124`): a family
  `T : α → (MvPolynomial →ₐ (MvPolynomial)[X])` with fields (obfuscated source names in
  parentheses): `w_pos` (`w030100`: `∀ v, 0 < w v`), `rk_injective` (`w165958`:
  `Function.Injective rk`), and readable `zero/hom/supp/ker`;
  `commT` (`w469112`): τ commutes with T-coefficients. M63624 proves the shift family is a
  SubstSystem (`shift_isSystem`) and `trans` is rankLower + commT. M28248 derives the
  coefficient consequences (weight/support bounds, a non-divisibility existence lemma).
- Derivations on Witt variables (M19258 Theta/Dc, M56470 Main): `isolate v` (`v384309`)
  views `MvPolynomial σ k` as polynomials in `X v` over the rest; `coeffsIn` (`w584355`)
  tracks coefficient subalgebras; `derivCoeff δ` (`w685942`) is coefficientwise derivation
  with the chain rule `deriv_eval`. For the specific derivation `D` of M56470 (recursion
  from ghost-component identities in M90070), everything is supported on
  `prefixSet i j = {v | v.1 ≠ i ∨ v.2 < j}` (`w499190` there) and `D` preserves it;
  `indepOf i f` (`v267199`: all `pderiv (i,l) f = 0`) interacts via `kernel_eq`, culminating
  in `pderiv_eq_zero` (`w521432`: `D F = 0 → ∀ j, pderiv (i,j) F = 0`) and
  `not_irreducible` (`w386705`).
- Resultants (M07981): Taylor-shift invariance and wtDegLE/wtDegGE bounds for resultants
  and Sylvester entries; `isolateMap` coefficient bounds are M11001.
- Local algebra at a point (M38002): `Loc Φ τ` (readable structure: monotone Φ, `τ ≠ 0`,
  `τ ∈ Φ.F (−1)`, `τ⁻¹ ∈ Φ.F 1`, and `loc`: units of F 0 plus F(−1) stay units), with
  `Φ.U c` (readable `U`: `c ≠ 0 ∧ c ∈ F 0 ∧ c⁻¹ ∈ F 0`). For `RatFunc k` at `a ∈ k`,
  `localFiltration` (`w513031`, from `poleSubgroup` `w672367`) is a Loc for `τ = X − a`
  (`exists_loc`, `w724722`), and uniform divisibility of evaluations gives coefficient
  divisibility (`pow_dvd_coeff`, `w179378`, via `linear_eval` `w251190`).
- Counting series: `ExpFn n m := Fin n × Fin (m+1) → ℕ` (`v174850`, abbrev) and
  `wtSeries x w A := ∑' a, if A a then x^(a.wt w) else 0` (`v296260`, M32042), where
  `a.wt w` (readable `wt`) is the weighted sum. M15210/M49862/M56457/M57844 develop the
  ENNReal geometric-series estimates (multivariate geometric tsum, tail sums, comparison
  at `z^(2T) = 2⁻¹`), including `exists_wtSeries_bound` (`v655071`, M57844).
- The good polynomial: `GoodPoly` (`v052606`, M32042) packages, for a matrix family `B'`,
  parameters `m μ₁ μ₂ T` and `P ≠ 0`: support in `{v.2 ≤ m}`, a degree bound, and three
  substitution bounds (`up`/`lo`/`pole` fields, already readable). M85062 constructs one:
  bounded exponents `ExpFn`, `polyOf` (`v185148`) assembling a polynomial from a finitely
  supported exponent function, three constraint index types (`ltType`/`gtType`/`midType`,
  sum `constraintType`), and a vanishing linear system whose solvability is the counting
  estimate; capstone `exists_goodPoly` (`w019377`).
- Elimination milestones: `gen` (readable, M28478) factors `P = U * P₁` with `U ∣ H^r`,
  `s * wtd H ≤ 2 * wtd U`, and multiplicities in `P₁` below `s/2`; `split` (readable)
  bounds `wtd H ≤ 2M`; `elim` (readable, M54146) produces, from coprime `P Q` of equal
  weighted degree supported below rank `l+1`, a nonzero `R` supported below rank `l` with
  controlled degree and with wtDegGE of `τP, τQ` transferring to `τR` — the rank-descent
  step. `exists_relPrime` (`w613539`, M28248) and `exists_H` (`w137133`, M77866) are the
  companion existence steps under SubstSystem hypotheses; `M63779` (`ev_mem_loc`,
  `v233583`) is the evaluation-membership theorem combining GoodPoly with a Loc.

### 3. Metric axioms, Spec, and tangent/flattening — namespaces `v921748.M`, `v921748`, `w451774.w207321`

Files: M65999, M59716, M11302 (Base, cluster 1), M76212, M64183, M92097, and the
coefficient engine M96161 (namespace `v921748` root).

- `between d x y r c` (`v445937`): `d x c = r * d x y ∧ d c y = (1−r) * d x y`.
- `MetricLike S` (`w879582`, M65999): a predicate `S` on distance-like functions closed
  under: `self` (diagonal 0), `comm` (symmetry), `triangle` (`w881442`), `pull` (pullback
  along any map), `scale` (positive rescaling), `lim` (pointwise/filter limits),
  `quadCond` (`w345583`: the four-point max-inequality quantified over all `m v`), and
  `sat` (saturation: embed into a space with exact between-points `m x y r` satisfying
  convexity estimates). Derived API: nonnegativity, uniqueness of between-points up to
  distance 0 (`betweenUnique`), convexity of betweenness (`conv`, readable).
- `isometricLine d γ` (`w207321`): `d (γ s) (γ t) = |s − t|` on `[−1,2]`;
  `distProfile S L` (`w931289`): `L s = d (γ s) A` for some isometric line in an S-space
  and point A. Profiles are 1-Lipschitz, convex (`convexOn`), and have a directional
  slope `β` (`slope_limit`); `flatten_metric` (`w098123`) builds a flat S-distance on
  `ℝ≥0 × ℝ≥0`, and `flat` (readable) extracts a norm-like `N` with `N (0,−1) = L 0` and
  `N (a,−1) ≤ L a` (`isNormFn` `w536022`: difference-distance is in S, positively
  homogeneous, `N (1,0) = 1`; hence `add`/`neg` for N and the parallelogram law
  `parallelogram` in M76212).
- Tangent spaces: `tangentCurve d o z` (`w488775`, M65999): `∃ C, ∀ᶠ e → 0⁺, d o (z e) ≤ e * C`
  (O(e)-curves at o). `tangentSpace` (`v439092`) builds an S-distance on these germs as the
  ultralimit of `e⁻¹ * d (z e) (z' e)`, characterized by liminf/limsup inequalities.
- `Spec K Y D` (readable, M59716): `D ∈ closure (Base K Y)` — distances obtained as limits
  of cluster-1 Base distances. `spec_axioms` (`w453991`): `Spec K` is MetricLike; every
  axiom is proved by closure_minimal/transport from Base (the `sat` axiom uses
  `extendGeodesic` and the closed-set ultrafilter lemma `closure_exists` in M11302).
- Saturation exactness and CAT: in `Sat.Line` (`w451774.w207321`, M92097), `satExact`
  (`v609327`) upgrades saturation to equality `E (m x y r) (m x y r') = |r−r'| * D x y`, and
  `cat` (readable) is the CAT(0)-style inequality
  `D c z² ≤ (1−r) D x z² + r D v z² − r(1−r) D x v²` for a between-point c.
  M64183 (`marginal`/`restrictV` kernel operations, plus `line_ineq` and `quad_ineq` for
  Spec distances) adapts the kernel marginalization of cluster 1 to this setting.
- The key inequality: `keyIneq d x y θ …` (`w165290`, M76212) is the concrete quadratic
  inequality (see definition) that (a) holds for `d φ` of every Multiplicative φ
  (`keyIneq_of_multiplicative`, proved via the coefficient engine below and level-set
  cardinalities `card_levelSet_le`/`pow_card_le`/`exists_exponent`), and (b) therefore
  holds at `θ = 1` for every Spec distance (`keyIneq_of_spec`, by closure).
- Coefficient engine (M96161, root namespace): `matCoeff M I J` (`v071449`) is the
  coefficient of `∏ c, (linPoly (M c))^(I c)` — a permanent-like coefficient functional,
  with a congruence principle (`rel`, readable), permutation equivariance, and a
  Bool-splitting factorization. The polynomials `H` (readable, recursive in `K[X]`) satisfy
  an orthogonality/divisibility relation (`pow_dvd_H`), yielding `factorable`
  (`v031281`) pieces and the identity decomposition `partitionOfOne` (`v629579`):
  the identity matrix on level sets is a sum of factorable matrices with a symmetry.
  This is the combinatorial input to `keyIneq_of_multiplicative`.

### 4. Permutations, encodings, and the sorting network — namespace `w933934` (proposed `Perm`), plus `Comp`, `W`, `Kernel.Sort`

Files: M04127 (W), M17382/M82482 (Comp), M72748, M50374, M46942, M05996, M04138,
M10576, M58372, M01956 (spec), M87013 (proof, in `Kernel.Sort`).

- `W.F := ZMod 2` (readable, M04127). `Comp.encode` (`w733006`, M17382) is
  `finFunctionFinEquiv : (Fin n → F) ≃ Fin (2^n)` read as a number (`∑ (a i).val * 2^i`),
  with `decode` (`w687516`, M82482) its inverse; `Comp.dependsOne` (`w843220`): a function
  `(ι → F) → F` of the form `x ↦ φ (x i)` for a computable unary φ — closed under
  post-composition, reindexing, constants, projections, and dependent if.
- `dependsLE A φ` (`w153461`, M72748): φ depends on at most `A` coordinates; the usual
  closure API (mono/combine/proj/const). `cardPowLE z c ι` (`w943200`): `card ι ≤ z^c`
  (z ≥ 2), closed under products/sums. Small arithmetic bounds (`pow_le_pow_of_ge_two`,
  `add_le_pow`, `mul_le_pow`, `le_pow_self`) support the counting.
- `Config` (`v479324`, M46942): record `(s, A, S, enc : Fin z ↪ W, hs : 1 ≤ s)` with
  capacity `boundFn Γ c := 2^c * (S + z^c)` and update `up` (readable).
- Permutation systems: `Lift π π' ε v` (readable, M05996): `π k (ε (o,f)) = ε (π' k o, f + v k o)`
  with `v` vanishing at fixed points of `π'`. `prodPerm` (`w313531`, M10576) is the
  product permutation on `X' × H`; `fiberPerms e` (`w145145`, M58372) is the centralizer
  of second-factor translations under `e : Y × Z ≃ X`, characterized by
  `p (e (y,w)) = e (σ y, w + v y)` (`mem_fiberPerms_iff`). `fiberDecomp n s π`
  (`v735472`): π decomposes over `≤ n` fibers times a cube `Cube s ≃ X` with all `π k` in
  `fiberPerms`. The `unfold` lemma (readable, M58372) reduces a decomposition at
  `s + finrank (ZMod 2) F` to a Lift at `s`. Supporting pieces: a coloring lemma
  (`exists_coloring`, needs `2|D| < |C|`, M05996), label types for the encoding
  (`labelType`/`quadType`/`tripleType` and their permutations, M04138 — the least
  transparent file in Q; see table), a residue-counting bound (`modCount_le`, M82482),
  and a linear separator over cubes (`linearSeparator`, M58372).
- Sorting network: `cmpStep l it p` (`w085452`, M01956): compare `it p` with `it (p + l.1)`,
  taking min if bit `l.2` of `p` is 0 and max otherwise. `sorts key L it` (`v424760`):
  running the comparator list `L` sorts `it` stably w.r.t. `key` (recursively: at each step,
  key-equal points stay key-equal only if already equal). The existence statement
  `sortingExists` (`w331293`): for every `u` there is a list of length `≤ (u+1)²` sorting
  every assignment for every monotone key.
  The proof (M87013, `Kernel.Sort`) builds three recursive lists — `pairList`
  (`v908000`: head step then lift), `sortList` (`v563531`: lift ∘ head ∘ lift of pairList),
  `mergeList` (`w564904`: head then lift) — and shows: `sortList` makes every assignment
  monotone in the numeric cube value `val` (`valMono_sortList`, via the level-interval
  invariant `levelInterval` and threshold characterization), and `mergeList` then gives
  key-injectivity (`key_inj_of_merge`). `sorting_proved` (`w178139`) assembles
  `sortList ++ mergeList` (length `≤ u² + u ≤ (u+1)²`) to prove `sortingExists`.

### 5. Finite-field walk — namespace `w983227` (proposed `FinField`)

Files: M96863, M84779, M11462, M63675 (the last also imports the Walsh/Fourier file M15507).

- `Val` (readable class, M96863): packages a finite field — fields `K` (readable),
  `[w674330 : Field K]` and `[w399631 : Fintype K]` (proposed field names `fieldK`/`fintypeK`;
  only documented here, not in `maps/symbols.json`). The file opens `Comp` and `W`:
  downstream, `Φ : (ι → F) → 𝕂` are functions from bit-assignments to the finite field.
- `rankOf S j` (`v857391`, M84779): the rank of `j` among `{i | S i}` under
  `Fintype.equivFin`, with `rankOf_lt` and injectivity on `S` (`rankOf_inj`; the same leaf
  `w165958` is also the `rk_injective` field of SubstSystem — see contested leaves).
- `walkStatement` (`w830890`, M11462): for all `a k` with `k ≤ a*a`, there are shifts
  `g : Fin (2 * 4^a) → Cube k` and constants `m C` such that for every finite type `J` and
  locations `loc : J → Cube k`, a walk `pos` (steps by `g` or staying, via `mv`) exists with
  a quadratic energy bound and a final-distribution bound (see the definition for the exact
  constants `4^a`, `1000`, `2^k`).
- Proof (M63675): one-step sampling on the cube (`exists_sampling_shifts`, `v027222`:
  from `exists_shifts_bound` in M15507, shifts approximate averages with variance
  `≤ 9/16 * ∑ f²`), then the abstract iteration over any fintype group
  (`exists_walk`, `w882565`, using `rankOf` to schedule moves), and finally
  `main_walk` (`v132757`) proving `walkStatement`.

## Interface exported to P/

Q is the `autoImplicit = true` foundational layer: P files import Q modules (only 108
distinct P modules do so directly; the rest receive the interface transitively through
P hubs — see `docs/method-and-scope.md`). The exported surface most relevant downstream:

- Kernel/Cone: `Cone`, `subord`/`≼`, `Bundle`/`mkBundle`, `ind`, `Cube`, `walsh`,
  `Subadditive`, `Multiplicative`, `g`/`d`, `ν'`.
- Witt: `Filtration`, `wtDegLE`/`wtDegGE`, `homogenize`, `mvFiltration`/`polyFiltration`/
  `boundedFiltration`, `memI`/`memR`, `ev`, `trans`, `shift`, `varWitt`, `matAct`,
  `SubstSystem`, `rankLower`, `commT`, `isolate`/`isolateVar`/`isolateMap`, `Loc`,
  `GoodPoly`, `wtSeries`, and the milestones `elim`, `split`, `gen`, `exists_goodPoly`,
  `exists_relPrime`, `exists_H`.
- Metric: `between`, `MetricLike`, `isometricLine`, `distProfile`, `flat`, `Base`, `Spec`,
  `spec_axioms`, `cat`, `keyIneq…`, `parallelogram`, `partitionOfOne`, `matCoeff`.
- Perm/Comp: `dependsLE`, `cardPowLE`, `Lift`, `fiberPerms`, `fiberDecomp`, `unfold`,
  `sortingExists`, `Comp.encode`/`decode`/`dependsOne`, `W.F`.
- FinField: `Val`, `rankOf`, `walkStatement`, `main_walk`.

## Contested leaves and other renamer hazards in Q

Leaf-keyed renaming is ambiguous for the following (full contexts in
`index/q_curation.md` and `maps/symbols.json` `alternatives`); a renamer must resolve by
full path, and the path-keyed entries in `maps/namespaces.json`/`maps/modules.json` are
the authority:

- Q-internal: `v036057` (Cone.subcone vs memR→memI), `v121055` (three contexts),
  `v233583`, `v376620` (three contexts), `v609327`, `w220534` (Witt baseChange def vs two
  lemmas), `w317477` (varWitt vs eqIndTriple), `w431753`, `w488775` (tangentCurve vs
  paramType), `w499190` (prefixSet vs constraintWt).
- Against P anchors (kept anchor-exact, Q names in `q_alternatives`):
  `v089970` (P `arithmeticAction` vs Q `matAct`), `v439092` (P `cone` vs Q `tangentSpace`),
  `v655071` (P `count` vs Q `exists_wtSeries_bound`).
- Structure fields are not declarations in the index; their proposed names (used above):
  Cone.`bound` (`w236842`, also a lemma leaf), MetricLike.`triangle` (`w881442`),
  MetricLike.`quadCond` (`w345583`), SubstSystem.`w_pos` (`w030100`) and
  `rk_injective` (`w165958`, also the rankOf injectivity lemma), Val.`fieldK` (`w674330`)
  and `fintypeK` (`w399631`).

## Per-file map (topological order)

Topo layer = canonical-variant graph layer (0 = no Q-internal imports). Direct Q imports
are module suffixes (`M32042` means `Q.M32042`). `projects` = number of projects containing
the module (14 = all but project-zeros, which has only the 35-file subset; 15 = everywhere).

| Q module | readable module | topo | projects | direct Q imports | summary |
|---|---|---|---|---|---|
| `Q.M04127` | `Q.W.Bit` | 0 | 15 | — | W.F = ZMod 2 |
| `Q.M15940` | `Q.Kernel.Basic` | 0 | 15 | — | subord relation, sumOf, Cube abbrev, Walsh matrix |
| `Q.M19235` | `Q.Kernel.Cone` | 0 | 15 | — | Cone structure and slice/multiplicative existence lemmas |
| `Q.M65999` | `Q.Metric.Axioms` | 0 | 15 | — | MetricLike axioms, isometric lines, distance profiles, tangent quotient, flattening |
| `Q.M94296` | `Q.Witt.CoeffZero` | 0 | 14 | — | two trivial MvPolynomial coefficient lemmas in the Witt root namespace |
| `Q.M96161` | `Q.Metric.CoeffDecomp` | 0 | 15 | — | permanent-like matrix coefficients, H polynomials, identity decomposition |
| `Q.M17382` | `Q.Comp.Basic` | 1 | 15 | M04127 | Comp indicator, one-coordinate dependence, binary encoding |
| `Q.M32042` | `Q.Witt.Defs` | 1 | 14 | M94296 | Filtration, weights on V n = Fin n x Nat, Witt-vector defs, SubstSystem, counting series |
| `Q.M36501` | `Q.Witt.EliminationBound` | 1 | 14 | M94296 | one numeric bound (8 (M+1)^2) used by the elimination theorem |
| `Q.M38425` | `Q.Kernel.Seminorm` | 1 | 15 | M15940;M19235 | subordination lemmas, indicator, bundled kernels, Subadditive/Multiplicative seminorms |
| `Q.M15210` | `Q.Witt.Series` | 2 | 14 | M32042 | ENNReal geometric-series inequalities for wtSeries |
| `Q.M18194` | `Q.Witt.WeightDegree` | 2 | 14 | M32042 | wtDegLE/wtDegGE algebra, homogenization, mvFiltration, aeval membership |
| `Q.M19258` | `Q.Witt.ThetaDeriv` | 2 | 14 | M32042 | isolateVar, coefficient subalgebras, coefficientwise derivation |
| `Q.M29380` | `Q.Kernel.LogDist` | 2 | 15 | M38425 | triple-equality indicator, log-distance g/d and their metric properties |
| `Q.M49862` | `Q.Witt.SeriesKernel` | 2 | 14 | M32042 | tail series identities and a kernel-vector existence lemma |
| `Q.M72748` | `Q.Perm.Depends` | 2 | 15 | M38425 | dependsLE (<= A coordinates) and cardPowLE predicate families |
| `Q.M82482` | `Q.Comp.Decode` | 2 | 15 | M17382 | decode inverse to encode and a residue-counting bound |
| `Q.M90070` | `Q.Witt.GhostCoeff` | 2 | 14 | M32042 | Witt ghost-component coefficient identities |
| `Q.M07981` | `Q.Witt.Resultant` | 3 | 14 | M18194 | resultant bounds under Taylor shifts and Sylvester matrices |
| `Q.M11001` | `Q.Witt.IsolateVar` | 3 | 14 | M18194 | isolateVar/isolateMap and coefficient degree bounds |
| `Q.M28248` | `Q.Witt.PolyFiltration` | 3 | 14 | M18194 | polyFiltration on polynomials in X and SubstSystem consequences |
| `Q.M28478` | `Q.Witt.DegreeFactor` | 3 | 14 | M18194 | weighted-degree power/one lemmas and the gen/split factorizations |
| `Q.M31110` | `Q.Witt.WittSubring` | 3 | 14 | M18194 | coeffScale/teichmuller multiplication, graded subrings, memI closure lemmas |
| `Q.M38002` | `Q.Witt.LocalFiltration` | 3 | 14 | M18194 | local filtration at a point of RatFunc, Loc structure, divisibility of coefficients |
| `Q.M50374` | `Q.Perm.IndicatorAgree` | 3 | 15 | M72748 | indicator nonzero implies the proposition; the agreeBelow encoding predicate |
| `Q.M51274` | `Q.Kernel.SumOf` | 3 | 15 | M29380 | sumOf closure under sums of card-many P-elements |
| `Q.M56457` | `Q.Witt.ProdBounds` | 3 | 14 | M15210 | double-factorial/product bounds and wtSeries comparisons at z^(2T)=2^-1 |
| `Q.M56470` | `Q.Witt.DerivationMain` | 3 | 14 | M19258 | the derivation D on Witt variables: support, independence, kernel consequences |
| `Q.M01956` | `Q.Perm.SortingSpec` | 4 | 15 | M50374 | comparator step, sorts predicate, sorting-existence statement |
| `Q.M38184` | `Q.Kernel.PowTwoCast` | 4 | 15 | M51274 | one cast lemma for powers of two |
| `Q.M46942` | `Q.Perm.Config` | 4 | 15 | M50374 | Config record and the boundFn capacity estimates |
| `Q.M54146` | `Q.Witt.Elimination` | 4 | 14 | M07981;M11001;M18194;M36501 | the elim theorem: a common structured factor at lower rank |
| `Q.M54411` | `Q.Witt.Basis` | 4 | 14 | M31110 | Verschiebung basis Witt vectors, Z predicate, memI/memR transfers |
| `Q.M57844` | `Q.Witt.SeriesBounds` | 4 | 14 | M56457 | wtSeries monotonicity/nonvanishing and the exists_wtSeries_bound statement |
| `Q.M79276` | `Q.Kernel.Walsh` | 4 | 15 | M51274 | sign function and Walsh matrix bicharacter/orthogonality lemmas |
| `Q.M97701` | `Q.Witt.EvalCompat` | 4 | 14 | M31110 | ev/trans/shift/matAct compatibility under ring maps |
| `Q.M05996` | `Q.Perm.PermBasics` | 5 | 15 | M46942 | Lift for permutation systems, a coloring lemma, counting/Cauchy-Schwarz lemmas |
| `Q.M28486` | `Q.Witt.BoundedFiltration` | 5 | 14 | M54411;M97701 | boundedFiltration and memI/memR membership of variable Witt vectors |
| `Q.M43683` | `Q.Witt.TruncatePow` | 5 | 14 | M38002;M54411 | truncation of powers of Witt vectors |
| `Q.M63624` | `Q.Witt.Shift` | 5 | 14 | M56470;M90070;M97701 | shift/trans systems, homogeneousFiltration, derivOfShift, SubstSystem instance |
| `Q.M67946` | `Q.Kernel.IndicatorZero` | 5 | 15 | M15940;M38184 | indicator of a false proposition is 0 |
| `Q.M77866` | `Q.Witt.ExistsH` | 5 | 14 | M28248;M28478;M54146 | exists D/H with vanishing constant-coefficient control |
| `Q.M87013` | `Q.Kernel.Sort` | 5 | 15 | M01956 | comparator lists: pairList/sortList/mergeList sorting proof |
| `Q.M04138` | `Q.Perm.Labels` | 6 | 15 | M05996 | label/quad/triple types and their permutations for the encoding |
| `Q.M15507` | `Q.Kernel.WalshFourier` | 6 | 15 | M01956;M67946;M79276 | Walsh orthogonality over R, Fourier expansion, shift existence |
| `Q.M49307` | `Q.Kernel.Extension` | 6 | 15 | M67946 | up/push for kernels and extension of multiplicative seminorms |
| `Q.M63779` | `Q.Witt.PoleWeight` | 6 | 14 | M28486;M43683 | shifted pole weight and the ev membership theorem at a Loc |
| `Q.M85062` | `Q.Witt.Counting` | 6 | 14 | M28486;M49862;M57844 | bounded exponents, polyOf, constraint types, exists_goodPoly |
| `Q.M09019` | `Q.Kernel.Nu` | 7 | 15 | M01956;M15940;M49307 | nu' seminorm from subordination counts and the domination bound |
| `Q.M10576` | `Q.Perm.ProdPerm` | 7 | 15 | M01956;M04138 | product permutations via embeddings and a port choice function |
| `Q.M62093` | `Q.Witt.RenameDegree` | 7 | 14 | M28486;M63624;M63779;M77866;M85062 | descending a bounded-degree polynomial to fewer variables |
| `Q.M04940` | `Q.Kernel.EqLog` | 8 | 15 | M09019;M15940;M38184;M49307;M67946;M79276 | eqInd/eqLog, subset product expansions, the quadruple condition for d |
| `Q.M58372` | `Q.Perm.FiberDecomp` | 8 | 15 | M10576 | fiberPerms centralizer, fiberDecomp predicate, the unfold (Lift) lemma |
| `Q.M11302` | `Q.Kernel.Base` | 9 | 15 | M01956;M04940;M09019;M15507;M46942;M58372;M87013 | Base distances from multiplicative seminorms, closure and geodesic extension |
| `Q.M59716` | `Q.Metric.Spec` | 10 | 15 | M11302;M65999 | Spec = closure(Base); Spec is MetricLike; norm-like consequences |
| `Q.M76212` | `Q.Metric.Counting` | 11 | 15 | M59716;M96161 | levelSet cardinalities, the key inequality, parallelogram law |
| `Q.M64183` | `Q.Metric.Marginal` | 12 | 15 | M49307;M76212 | marginal/restrictV kernels and CAT-style inequalities for Spec |
| `Q.M92097` | `Q.Metric.CAT` | 13 | 15 | M17382;M58372;M64183 | exact saturation and the CAT(0)-style betweenness inequality |
| `Q.M96863` | `Q.FinField.Val` | 13 | 15 | M17382;M58372;M64183;M82482 | Val class packaging a finite field; opens Comp/W |
| `Q.M84779` | `Q.FinField.Rank` | 14 | 15 | M96863 | rankOf enumeration of a subtype and its injectivity |
| `Q.M11462` | `Q.FinField.WalkStatement` | 15 | 15 | M84779 | the walkStatement Prop (w830890) |
| `Q.M63675` | `Q.FinField.Walk` | 16 | 15 | M11462;M15507 | sampling shifts on the cube and the iterated walk bound proving walkStatement |
