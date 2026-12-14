module
public import P.M25134
public import P.M62924

@[expose] public section

noncomputable section
namespace w439130.v875870
open AlgebraicGeometry NumberField Module MvPolynomial TopologicalSpace IsDedekindDomain
  w439130.V.w052580 w667230

namespace w257671

variable {k : Type} [Field k] [NumberField k]

private def w754557 (V : w596018 k) (b : Fin (V.M + 1))
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) : V.K :=
  aeval (fun i => V.coord i / V.coord b) (g.map (algebraMap (𝓞 k) k))

omit [NumberField k] in
private theorem w416151 {K : Type} [Field K] [Algebra k K] {n : ℕ}
    (G : MvPolynomial (Fin n) (𝓞 k)) {d : ℕ} (hG : G.IsHomogeneous d) (y : Fin n → K) (c : K) :
    aeval (fun i => y i / c) (G.map (algebraMap (𝓞 k) k)) =
      aeval y (G.map (algebraMap (𝓞 k) k)) / c ^ d := by
  classical
  simp only [aeval_def, eval₂_map]
  rw [eval₂_eq', eval₂_eq', Finset.sum_div]
  refine Finset.sum_congr rfl fun α hα => ?_
  have w795580 : ∑ i, α i = d := by
    have h := hG (mem_support_iff.1 hα)
    rw [← h, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  rw [mul_div_assoc]
  congr 1
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, w795580]

omit [NumberField k] in
private theorem w986139 (V : w596018 k) {x : V.X} {b : Fin (V.M + 1)}
    (hx : x ∈ (V.w667821 b).1) (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) :
    w078076 x (w754557 V b g) := by
  refine (V.w663707 b _).2 ?_ x hx
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_, rfl⟩

omit [NumberField k] in
private theorem w331018 (V : w596018 k) {F : Type} [Field F] [Algebra k F]
    (P : (w937455 V).v294081 F) {n : ℕ} (t : Fin n → V.K) (ht : ∀ i, w078076 P.pt (t i))
    (p : MvPolynomial (Fin n) k) :
    w078076 P.pt (aeval t p) ∧ P.v080867 (aeval t p) = aeval (fun i => P.v080867 (t i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact ⟨w956822 (V := w937455 V) P.pt a, P.v728586 a⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨(w461946 P.pt).add_mem hp.1 hq.1, by rw [P.w127389 hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact ⟨(w461946 P.pt).mul_mem hp.1 (ht i), by rw [P.w289981 hp.1 (ht i), hp.2]⟩

omit [NumberField k] in
private theorem w666447 (V : w596018 k) {F : Type} [Field F] [Algebra k F]
    (P : (w937455 V).v294081 F) {b : Fin (V.M + 1)} (hP : P.pt ∈ (V.w667821 b).1)
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) :
    P.v080867 (w754557 V b g) =
      aeval (fun i => P.v080867 (V.coord i / V.coord b)) (g.map (algebraMap (𝓞 k) k)) :=
  (w331018 V P _ (fun i => (V.w483615 b P.pt).1 hP i) _).2

omit [NumberField k] in
private theorem w382671 (V : w596018 k) (b : Fin (V.M + 1)) :
    ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ x, x ∉ Z → x ∈ (V.w667821 b).1 := by
  refine ⟨⟨((V.w667821 b).1 : Set V.X)ᶜ, (V.w667821 b).1.isOpen.isClosed_compl⟩, ?_, ?_⟩
  · intro h
    have hη : genericPoint V.X ∈ (V.w667821 b).1 :=
      (V.w483615 b _).2 fun i => w760595 _
    have : genericPoint V.X ∈ (⊤ : Closeds V.X) := trivial
    rw [← h] at this
    exact this hη
  · exact fun x hx => by_contra fun h => hx h

private theorem w352749 (V : w596018 k) (D : V.X.IdealSheafData) :
    ∃ (r : ℕ) (g : Fin r → MvPolynomial (Fin (V.M + 1)) (𝓞 k)), (∀ i, V.w936987 D (g i)) ∧
      ∀ G, V.w936987 D G → G ∈ Ideal.span (Set.range g) := by
  classical
  obtain ⟨s, hsS, w477261⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    {G : MvPolynomial (Fin (V.M + 1)) (𝓞 k) | V.w936987 D G}).1
      (IsNoetherian.noetherian (Ideal.span {G | V.w936987 D G}))
  refine ⟨s.card, fun i => (s.equivFin.symm i : MvPolynomial _ _),
    fun i => hsS (s.equivFin.symm i).2, fun G hG => ?_⟩
  have hrange : Set.range (fun i => (s.equivFin.symm i : MvPolynomial (Fin (V.M + 1)) (𝓞 k))) =
      (s : Set _) := by
    ext x
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (s.equivFin.symm i).2, fun hx => ⟨s.equivFin ⟨x, hx⟩, by simp⟩⟩
  have hmem : G ∈ Ideal.span {G | V.w936987 D G} := Ideal.subset_span hG
  rw [hrange]
  change G ∈ Submodule.span _ _ at hmem
  rw [w477261] at hmem
  exact hmem

omit [NumberField k] in
private theorem w034843 {F : Type} [Field F] [NumberField F] [Algebra k F]
    {n : ℕ} (w : HeightOneSpectrum (𝓞 F)) (z : Fin n → F) (hz : ∀ j, w.valuation F (z j) ≤ 1)
    (c : MvPolynomial (Fin n) (𝓞 k)) :
    w.valuation F (aeval z (c.map (algebraMap (𝓞 k) k))) ≤ 1 := by
  induction c using MvPolynomial.induction_on with
  | C a =>
    rw [map_C, aeval_C]
    exact w.valuation_le_one (K := F) ⟨algebraMap k F a, IsIntegral.algebraMap a.2⟩
  | add p q hp hq =>
    rw [map_add, map_add]
    exact le_trans (Valuation.map_add _ _ _) (max_le hp hq)
  | mul_X p j hp =>
    rw [map_mul, map_X, map_mul, aeval_X, map_mul]
    exact mul_le_one' hp (hz j)

omit [NumberField k] in
private theorem w051811 {F : Type} [Field F] [NumberField F] [Algebra k F]
    {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) (𝓞 k)) (G : MvPolynomial (Fin n) (𝓞 k))
    (hG : G ∈ Ideal.span (Set.range g)) (w : HeightOneSpectrum (𝓞 F)) (z : Fin n → F)
    (hz : ∀ j, w.valuation F (z j) ≤ 1)
    (hg : ∀ i, w.valuation F (aeval z ((g i).map (algebraMap (𝓞 k) k))) < 1) :
    w.valuation F (aeval z (G.map (algebraMap (𝓞 k) k))) < 1 := by
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hg i
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, map_add]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)
  | smul c x _ hx =>
    rw [smul_eq_mul, map_mul, map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (w034843 w z hz c)) hx

omit [NumberField k] in
private theorem w367985 {F : Type} [Field F] [NumberField F] [Algebra k F] {n : ℕ}
    (G : MvPolynomial (Fin n) (𝓞 k)) (e : ℕ) (hG : G.IsHomogeneous e) (y : Fin n → F)
    (hy : aeval y (G.map (algebraMap (𝓞 k) k)) ≠ 0) :
    {w : HeightOneSpectrum (𝓞 F) | ∃ b, y b ≠ 0 ∧
      (∀ i, w.valuation F (y i) ≤ w.valuation F (y b)) ∧
      w.valuation F (aeval (fun i => y i / y b) (G.map (algebraMap (𝓞 k) k))) < 1}.Finite := by
  set w207723 := aeval y (G.map (algebraMap (𝓞 k) k)) with w312585
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) w207723⁻¹).union
    (Set.finite_iUnion fun i => HeightOneSpectrum.Support.finite (𝓞 F) (y i))).subset ?_
  rintro w ⟨b, hb, -, hlt⟩
  by_contra hw
  simp only [Set.mem_union, Set.mem_iUnion, HeightOneSpectrum.Support, Set.mem_ofPred_eq,
    not_or, not_exists, not_lt] at hw
  obtain ⟨h1, h2⟩ := hw
  rw [w416151 G hG y (y b), ← w312585, map_div₀, map_pow] at hlt
  have w435335 : 1 ≤ w.valuation F w207723 := by
    rw [map_inv₀] at h1
    exact (inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))).1 h1
  have hyb : w.valuation F (y b) ^ e ≤ 1 := pow_le_one' (h2 b) e
  have hpos : w.valuation F (y b) ^ e ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hb)
  have : w.valuation F w207723 ≤ w.valuation F w207723 / w.valuation F (y b) ^ e := by
    rw [le_div_iff₀ (zero_lt_iff.2 hpos)]
    exact mul_le_of_le_one_right' hyb
  exact absurd (w435335.trans this) (not_le.2 hlt)

private theorem w584583 {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (x y : F) :
    w877358.norm (.inr w) x ≤ w877358.norm (.inr w) y ↔
      w.maximalIdeal.valuation F x ≤ w.maximalIdeal.valuation F y := by
  change w x ≤ w y ↔ _
  rw [← FinitePlace.norm_embedding_eq, ← FinitePlace.norm_embedding_eq,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_le_coe]
  exact (WithZeroMulInt.toNNReal_strictMono
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal)).le_iff_le

omit [NumberField k] in
private theorem w690661 (V : w596018 k) {D : V.X.IdealSheafData}
    {D' : (w937455 V).v211053} (hD : w628910 D) (w469651 : w817116 D' D) {x : V.X}
    (hx : x ∉ D'.v843634) : x ∉ D.support := by
  intro hxD
  obtain ⟨-, U, hxU, n, f, J, -, w382373⟩ := hD x
  have hu := w469651 U (∏ i ∈ J, f i) x hxU w382373
  have hx' : w784698 (V := w937455 V) x (D'.eqn x) := by
    simpa [v211053.v843634] using hx
  have hunit : w784698 (V := w937455 V) x
      (algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU (∏ i ∈ J, f i))) := by
    have := hu.mul hx'
    rwa [div_mul_cancel₀ _ (v211053.w707000 _ _)] at this
  rw [w151150] at hunit
  rw [D.mem_support_iff_of_mem hxU] at hxD
  exact (Scheme.mem_zeroLocus_iff _ _ _).1 hxD _ (w382373 ▸ Ideal.mem_span_singleton_self _)
    ((Scheme.mem_basicOpen _ _ x hxU).2 hunit)

private theorem w202573 (V : w596018 k) {D : V.X.IdealSheafData}
    {D' : (w937455 V).v211053} (hD : w628910 D) (w469651 : w817116 D' D)
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (w573381 : V.w936987 D g) (x : V.X)
    (b : Fin (V.M + 1)) (hx : x ∈ (V.w667821 b).1) :
    ∃ e : ℕ, w078076 x (w754557 V b g ^ e / D'.eqn x) := by
  classical
  obtain ⟨-, U, hxU, n, f, J, -, w382373⟩ := hD x
  obtain ⟨s, w718680, hxs⟩ := U.2.exists_basicOpen_le (V := (V.w667821 b).1) ⟨x, hx⟩ hxU
  set U' : V.X.affineOpens := V.X.affineBasicOpen s with hU'
  have w368280 : U' ≤ U := V.X.affineBasicOpen_le s
  set h' : Γ(V.X, U'.1) :=
    (V.X.presheaf.map (CategoryTheory.homOfLE w368280).op).hom (∏ i ∈ J, f i) with hh'
  have w547959 : D.ideal U' = Ideal.span {h'} := by
    rw [← D.map_ideal w368280, w382373, Ideal.map_span, Set.image_singleton]
  have w181987 : x ∈ U'.1 := hxs
  have w621273 : ∀ z ∈ U'.1, z ∈ (V.w667821 b).1 := fun z hz => w718680 hz
  have : Nonempty U'.1 := ⟨⟨x, w181987⟩⟩
  obtain ⟨sq, hsq⟩ := (w877636 U'.2 (w754557 V b g)).2
    fun z hz => w986139 V (w621273 z hz) g
  have w062432 : sq ∈ (Ideal.span {h'}).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro p ⟨hp, hpp⟩
    let P : PrimeSpectrum Γ(V.X, U'.1) := ⟨p, hpp⟩
    have hz : U'.2.fromSpec P ∈ U'.1 := w993875 U'.2 P
    have w201816 : U'.2.fromSpec P ∈ D.support := by
      rw [D.mem_support_iff_of_mem hz, Scheme.mem_zeroLocus_iff]
      intro a ha hza
      rw [w547959] at ha
      have h1 : P ∈ U'.2.fromSpec ⁻¹ᵁ V.X.basicOpen a := hza
      rw [U'.2.fromSpec_preimage_basicOpen] at h1
      exact h1 (hp ha)
    obtain ⟨c, hc, w173639⟩ := w573381.2 _ w201816 b (w621273 _ hz)
    let _ : Algebra Γ(V.X, U'.1) (V.X.presheaf.stalk (U'.2.fromSpec P)) :=
      TopCat.Presheaf.algebra_section_stalk V.X.presheaf ⟨U'.2.fromSpec P, hz⟩
    have : IsLocalization.AtPrime (V.X.presheaf.stalk (U'.2.fromSpec P)) P.asIdeal :=
      U'.2.isLocalization_stalk' P hz
    have w732136 : algebraMap Γ(V.X, U'.1) (V.X.presheaf.stalk (U'.2.fromSpec P)) sq = c := by
      apply w860346 (U'.2.fromSpec P)
      refine ((Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hz sq).trans hsq).trans ?_
      exact w173639.symm
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (V.X.presheaf.stalk (U'.2.fromSpec P)) P.asIdeal sq).1 (w732136 ▸ hc)
  obtain ⟨e, he⟩ := w062432
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 he
  refine ⟨e, ?_⟩
  have w889936 := w469651 U' h' x w181987 w547959
  have hg : algebraMap _ V.K (V.X.presheaf.germ U'.1 x w181987 h') =
      V.X.germToFunctionField U'.1 h' :=
    Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) w181987 h'
  have hq : w754557 V b g ^ e =
      V.X.germToFunctionField U'.1 a * V.X.germToFunctionField U'.1 h' := by
    rw [← hsq, ← map_pow, ← ha, map_mul]
  rw [hq, mul_div_assoc, ← hg]
  exact (w461946 x).mul_mem ⟨V.X.presheaf.germ U'.1 x w181987 a,
    Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) w181987 a⟩ w889936.2.1

private theorem w605107 (V : w596018 k) {A : (w937455 V).v211053}
    (hA : w941913 V A) (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) {d : ℕ}
    (hg : g.IsHomogeneous d) {x : V.X} {b : Fin (V.M + 1)} (hx : x ∈ (V.w667821 b).1) :
    ∃ u : V.K, w078076 x u ∧ w754557 V 0 g * A.eqn x ^ d = w754557 V b g * u ^ d := by
  have h0 : V.coord 0 ≠ 0 := V.w979042 0
  have hb : V.coord b ≠ 0 := V.w979042 b
  have hAx : A.eqn x ≠ 0 := A.w707000 x
  have hu := hA b x hx
  refine ⟨A.eqn x / (V.coord 0 / V.coord b), ?_, ?_⟩
  · simpa [inv_div] using hu.2.2
  · have key : w754557 V b g = w754557 V 0 g / (V.coord b / V.coord 0) ^ d := by
      rw [w754557, w754557, ← w416151 g hg _ _]
      simp only [div_div_div_cancel_right₀ h0]
    rw [key]
    field_simp
    ring

private theorem w505241 (V : w596018 k)
    {D' A : (w937455 V).v211053} (hA : w941913 V A)
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) {d : ℕ} (hg : g.IsHomogeneous d) (e : ℕ) (x : V.X)
    (h : w078076 x (w754557 V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)))) :
    w078076 x
      (w754557 V 0 g ^ (e + 1) * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ (((e + 1) * d : ℕ) : ℤ))) := by
  obtain ⟨b, hb⟩ := V.w531633 x
  obtain ⟨u, hu, w354415⟩ := w605107 V hA g hg hb
  have hreg : w078076 x (w754557 V 0 g * A.eqn x ^ d) := by
    rw [w354415]
    exact (w461946 x).mul_mem (w986139 V hb g) ((w461946 x).pow_mem hu d)
  have : w754557 V 0 g ^ (e + 1) * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ (((e + 1) * d : ℕ) : ℤ)) =
      w754557 V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)) *
        (w754557 V 0 g * A.eqn x ^ d) := by
    simp only [zpow_natCast, add_mul, one_mul, pow_add, pow_one]
    ring
  rw [this]
  exact (w461946 x).mul_mem h hreg

private theorem w472947 (V : w596018 k) {D : V.X.IdealSheafData}
    {D' A : (w937455 V).v211053} (hD : w628910 D) (w469651 : w817116 D' D)
    (hA : w941913 V A) (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) {d : ℕ}
    (hg : g.IsHomogeneous d) (w573381 : V.w936987 D g) (x : V.X) :
    ∃ e : ℕ, w078076 x
      (w754557 V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ))) := by
  obtain ⟨b, hb⟩ := V.w531633 x
  obtain ⟨e, he⟩ := w202573 V hD w469651 g w573381 x b hb
  obtain ⟨u, hu, w354415⟩ := w605107 V hA g hg hb
  refine ⟨e, ?_⟩
  have : w754557 V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)) =
      w754557 V b g ^ e / D'.eqn x * (u ^ d) ^ e := by
    rw [zpow_natCast, zpow_neg_one, pow_mul']
    have : w754557 V 0 g ^ e * ((D'.eqn x)⁻¹ * (A.eqn x ^ d) ^ e) =
        (w754557 V 0 g * A.eqn x ^ d) ^ e * (D'.eqn x)⁻¹ := by ring
    rw [this, w354415]
    ring
  rw [this]
  exact (w461946 x).mul_mem he ((w461946 x).pow_mem ((w461946 x).pow_mem hu d) e)

omit [NumberField k] in
private theorem w983466 (V : w596018 k)
    {D' A : (w937455 V).v211053} (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (d e : ℕ) (x : V.X)
    (h : w078076 x (w754557 V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)))) :
    ∃ U : V.X.Opens, x ∈ U ∧ ∀ y ∈ U,
      w078076 y (w754557 V 0 g ^ e * (D'.eqn y ^ (-1 : ℤ) * A.eqn y ^ ((e * d : ℕ) : ℤ))) := by
  obtain ⟨U₁, hx₁, h₁⟩ := w911687 h
  obtain ⟨U₂, hx₂, h₂⟩ := D'.locally x
  obtain ⟨U₃, hx₃, h₃⟩ := A.locally x
  refine ⟨U₁ ⊓ U₂ ⊓ U₃, ⟨⟨hx₁, hx₂⟩, hx₃⟩, fun y hy => ?_⟩
  obtain ⟨⟨hy₁, hy₂⟩, w731926⟩ := hy
  obtain ⟨w252782, w215061, hAx, w771466⟩ : D'.eqn x ≠ 0 ∧ D'.eqn y ≠ 0 ∧ A.eqn x ≠ 0 ∧ A.eqn y ≠ 0 :=
    ⟨D'.w707000 x, D'.w707000 y, A.w707000 x, A.w707000 y⟩
  have : w754557 V 0 g ^ e * (D'.eqn y ^ (-1 : ℤ) * A.eqn y ^ ((e * d : ℕ) : ℤ)) =
      w754557 V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ)) *
        (D'.eqn x / D'.eqn y) * ((A.eqn x / A.eqn y)⁻¹) ^ (e * d) := by
    rw [zpow_natCast, zpow_natCast, zpow_neg_one, zpow_neg_one, inv_div]
    have hn : A.eqn x ^ (e * d) ≠ 0 := pow_ne_zero _ hAx
    rw [div_pow]
    field_simp
  rw [this]
  exact (w461946 y).mul_mem ((w461946 y).mul_mem (h₁ y hy₁) (h₂ y hy₂).2.1)
    ((w461946 y).pow_mem (h₃ y w731926).2.2 _)

private theorem w934921 (V : w596018 k) {D : V.X.IdealSheafData}
    {D' A : (w937455 V).v211053} (hD : w628910 D) (w469651 : w817116 D' D)
    (hA : w941913 V A) (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) {d : ℕ}
    (hg : g.IsHomogeneous d) (w573381 : V.w936987 D g) :
    ∃ e : ℕ, ∀ x, w078076 x
      (w754557 V 0 g ^ e * (D'.eqn x ^ (-1 : ℤ) * A.eqn x ^ ((e * d : ℕ) : ℤ))) := by
  let R : ℕ → V.X → Prop := fun e y =>
    w078076 y (w754557 V 0 g ^ e * (D'.eqn y ^ (-1 : ℤ) * A.eqn y ^ ((e * d : ℕ) : ℤ)))
  let O : ℕ → Set V.X := fun e => {y | ∃ U : V.X.Opens, y ∈ U ∧ ∀ z ∈ U, R e z}
  have hO : ∀ e, IsOpen (O e) := fun e => by
    refine isOpen_iff_forall_mem_open.2 fun y ⟨U, hy, hU⟩ => ⟨U, fun z hz => ⟨U, hz, hU⟩, U.2, hy⟩
  have hmono : Monotone O := by
    refine monotone_nat_of_le_succ fun e y ⟨U, hy, hU⟩ => ⟨U, hy, fun z hz => ?_⟩
    exact w505241 V (D' := D') hA g hg e z (hU z hz)
  have hcover : (Set.univ : Set V.X) ⊆ ⋃ e, O e := fun x _ => by
    obtain ⟨e, he⟩ := w472947 V hD w469651 hA g hg w573381 x
    obtain ⟨U, hx, hU⟩ := w983466 V (D' := D') (A := A) g d e x he
    exact Set.mem_iUnion.2 ⟨e, U, hx, hU⟩
  have : CompactSpace V.X := QuasiCompact.compactSpace_of_compactSpace V.toBase
  obtain ⟨e, he⟩ := isCompact_univ.elim_directed_cover O hO hcover hmono.directed_le
  exact ⟨e, fun x => (he (Set.mem_univ x)).elim fun U ⟨hx, hU⟩ => hU x hx⟩

end w257671

open w257671 in
theorem w084306 : w257671 := by
  intro hPL w640196 w445303 w252779 hSB hHG w684204 k _ _ V D D' l hD w469651 hl
  classical
  obtain ⟨A, hA, -⟩ := w252779 k V
  obtain ⟨w053395, w403622⟩ := w445303 k (w937455 V) A
  obtain ⟨r, g, w247319, w477261⟩ := w352749 V D
  choose d hd using fun i => (w247319 i).1
  choose e he using fun i => w934921 V hD w469651 hA (g i) (hd i) (w247319 i)
  obtain ⟨w065886, hZc, w841452⟩ := w382671 V 0
  have w114966 : ∀ i, ∃ (Z : Closeds V.X) (N : ℕ+), Z ≠ ⊤ ∧ ∀ (F : Type) [Field F] [NumberField F]
      [Algebra k F] (P : (w937455 V).v294081 F) (w : w877358 F), P.pt ∉ Z → w754557 V 0 (g i) ≠ 0 →
        Real.log (w.norm (P.v080867 (w754557 V 0 (g i) ^ e i))) ≤
          -l F P w + ((e i * d i : ℕ) : ℝ) * w053395 F P w + Real.log (w.bound N) := by
    intro i
    by_cases h0 : w754557 V 0 (g i) = 0
    · exact ⟨w065886, 1, hZc, fun F _ _ _ P w _ h => absurd h0 h⟩
    obtain ⟨Z, N, w512847, hb⟩ := hSB k (w937455 V) (Fin 2) ![D', A] ![l, w053395]
      ![-1, ((e i * d i : ℕ) : ℤ)] (w754557 V 0 (g i) ^ e i)
      (by intro j; fin_cases j <;> simpa) (pow_ne_zero _ h0)
      (by intro x; simpa [Fin.prod_univ_two] using he i x)
    refine ⟨Z, N, w512847, fun F _ _ _ P w hP _ => ?_⟩
    have := hb F P w hP
    simpa [Fin.sum_univ_two] using this
  choose w381933 w788649 w796781 w679712 using w114966
  have w459112 : ∀ x b, x ∈ (V.w667821 b).1 → ∃ u : V.K, w784698 (V := w937455 V) x u ∧
      A.eqn x = V.coord 0 / V.coord b * u := by
    intro x b hx
    have h := hA b x hx
    refine ⟨(V.coord 0 / V.coord b / A.eqn x)⁻¹, h.v308409, ?_⟩
    have h1 : V.coord 0 / V.coord b ≠ 0 := div_ne_zero (V.w979042 0) (V.w979042 b)
    rw [inv_div, ← mul_div_assoc, mul_div_cancel_left₀ _ h1]
  obtain ⟨w335606, w697783, CA, w155338, hgen⟩ := hHG k (w937455 V) A w053395 (V.M + 1)
    (fun j => V.coord j / V.coord 0) w403622
    (by
      intro j x
      obtain ⟨b, hb⟩ := V.w531633 x
      obtain ⟨u, hu, w960908⟩ := w459112 x b hb
      have : V.coord j / V.coord 0 * A.eqn x ^ 1 = V.coord j / V.coord b * u := by
        rw [pow_one, w960908]
        field_simp [V.w979042 0, V.w979042 b]
      change w078076 x (V.coord j / V.coord 0 * A.eqn x ^ 1)
      rw [this]
      exact (w461946 x).mul_mem ((V.w483615 b x).1 hb j) hu.2.1)
    (by
      intro x
      obtain ⟨b, hb⟩ := V.w531633 x
      obtain ⟨u, hu, w960908⟩ := w459112 x b hb
      refine ⟨b, ?_⟩
      have : V.coord b / V.coord 0 * A.eqn x = u := by
        rw [w960908]
        field_simp [V.w979042 0, V.w979042 b]
      rw [this]
      exact hu)
  obtain ⟨w856916, w070465, w004666⟩ := (w684204 k (w937455 V)).2.1 D'
  obtain ⟨w970999, w081952, w819617⟩ := (w684204 k (w937455 V)).2.2 (Fin r) w381933 w796781
  obtain ⟨Z, w512847, w776354⟩ := (w684204 k (w937455 V)).2.2 (Fin 4) ![w970999, w335606, w065886, w856916]
    (by intro j; fin_cases j <;> simpa)
  have w775134 : w970999 ≤ Z := by simpa using w776354 0
  have w440767 : w335606 ≤ Z := by simpa using w776354 1
  have w537676 : w065886 ≤ Z := by simpa using w776354 2
  have w636056 : w856916 ≤ Z := by simpa using w776354 3
  refine ⟨Z, ∏ i, (w697783 ^ (e i * d i) * w788649 i), w512847, ?_⟩
  intro F _ _ _ P c w144009 hc
  have hP0 : P.pt ∈ (V.w667821 0).1 := w841452 _ fun h => w144009 (w537676 h)
  have w883164 : P.pt ∉ D'.v843634 := fun h => w144009 (w636056 (w004666 h))
  have w239323 : P.pt ∉ w335606 := fun h => w144009 (w440767 h)
  have hPs : ∀ i, P.pt ∉ w381933 i := fun i h => w144009 (w775134 (w819617 i h))
  set u : Fin (V.M + 1) → F := fun j => P.v080867 (V.coord j / V.coord 0) with hu
  have hu0 : u 0 = 1 := by
    simp only [hu, div_self (V.w979042 0)]
    rw [← map_one (algebraMap k V.K), v294081.v728586, map_one]
  have w003997 : (c • fun i => P.v080867 (V.coord i / V.coord 0)) = fun j => c * u j :=
    funext fun j => by simp [hu]
  rw [w003997]
  refine ⟨?_, ?_⟩
  · have hxD : P.pt ∉ D.support := w690661 V hD w469651 w883164
    obtain ⟨G, w659517, w941003, w405861, w690464⟩ := w640196 k V D P.pt hxD
    obtain ⟨cc, hcc, w657830⟩ := w690464 0 hP0
    have w992894 : aeval u (G.map (algebraMap (𝓞 k) k)) ≠ 0 := by
      rw [← w666447 V P hP0 G, v294081.w603097]
      have : w754557 V 0 G = algebraMap _ V.K cc := w657830.symm
      rw [this]
      exact w151150.2 hcc
    have hy : aeval (fun j => c * u j) (G.map (algebraMap (𝓞 k) k)) ≠ 0 := by
      intro h0
      apply w992894
      have := w416151 G w941003 (fun j => c * u j) c
      simp only [mul_div_cancel_left₀ _ hc] at this
      rw [this, h0, zero_div]
    refine (w367985 G w659517 w941003 _ hy).subset ?_
    intro w hw
    exact hw G w405861
  · intro w hnot
    simp only [w596018.w319065] at hnot
    push Not at hnot
    obtain ⟨G, w405861, hG⟩ := hnot
    set v := w.maximalIdeal.valuation F with w573381
    set wp : w877358 F := .inr w with hwp
    obtain ⟨w277002, -, w055743⟩ := Finset.exists_max_image Finset.univ (fun j => v (c * u j))
      Finset.univ_nonempty
    have hy0 : c * u 0 ≠ 0 := by rw [hu0, mul_one]; exact hc
    have w793801 : c * u w277002 ≠ 0 := by
      intro h
      have := w055743 0 (Finset.mem_univ _)
      rw [h, map_zero] at this
      exact hy0 ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
    have w216412 : u w277002 ≠ 0 := right_ne_zero_of_mul w793801
    have w417284 := hG w277002 w793801 (fun j => w055743 j (Finset.mem_univ _))
    set z : Fin (V.M + 1) → F := fun j => c * u j / (c * u w277002) with hz
    have w706942 : ∀ j, v (z j) ≤ 1 := by
      intro j
      rw [hz, map_div₀]
      exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 w793801))).2
        (w055743 j (Finset.mem_univ _))
    obtain ⟨i, hi⟩ : ∃ i, 1 ≤ v (aeval z ((g i).map (algebraMap (𝓞 k) k))) := by
      by_contra hcon
      push Not at hcon
      exact absurd (w051811 g G (w477261 G w405861) w.maximalIdeal z w706942 hcon)
        (not_lt.2 w417284)
    obtain ⟨hmul, w700477, -, -, -⟩ := hPL F
    have w000006 : ∀ x y, wp.norm (x * y) = wp.norm x * wp.norm y := fun x y => (hmul wp x y).1
    have hnpos : ∀ x, x ≠ 0 → 0 < wp.norm x := fun x hx =>
      lt_of_le_of_ne (hmul wp x x).2.2.1 (Ne.symm fun h => hx ((hmul wp x x).2.2.2.1.1 h))
    have hn1 : wp.norm 1 = 1 := map_one w
    have w487479 : ∀ x (m : ℕ), wp.norm (x ^ m) = wp.norm x ^ m := by
      intro x m
      induction m with
      | zero => simp [hn1]
      | succ m ih => rw [pow_succ, w000006, ih, pow_succ]
    have w023175 : ∀ N N' : ℕ+, Real.log (wp.bound (N * N')) =
        Real.log (wp.bound N) + Real.log (wp.bound N') := by
      intro N N'
      have h1 := (w700477 wp N N').1
      have h2 := (w700477 wp N' N).1
      rw [(w700477 wp N N').2.1, Real.log_mul (by linarith) (by linarith)]
    have w736360 : ∀ N : ℕ+, 0 ≤ Real.log (wp.bound N) := fun N => Real.log_nonneg (w700477 wp N N).1
    have w210719 : ∀ (N : ℕ+) (m : ℕ), Real.log (wp.bound (N ^ m)) = m * Real.log (wp.bound N) := by
      intro N m
      induction m with
      | zero =>
        have h := w023175 1 1
        rw [mul_one] at h
        simp only [pow_zero, Nat.cast_zero, zero_mul]
        linarith
      | succ m ih => rw [pow_succ, w023175, ih]; push_cast; ring
    have w047276 : ∀ (f : V.K) (m : ℕ), w078076 P.pt f →
        P.v080867 (f ^ m) = P.v080867 f ^ m ∧ w078076 P.pt (f ^ m) := by
      intro f m hf
      induction m with
      | zero =>
        refine ⟨?_, ?_⟩
        · rw [pow_zero, pow_zero, ← map_one (algebraMap k V.K), v294081.v728586, map_one]
        · rw [pow_zero, ← map_one (algebraMap k V.K)]
          exact w956822 _ _
      | succ m ih =>
        refine ⟨?_, ?_⟩
        · rw [pow_succ, P.w289981 ih.2 hf, ih.1, pow_succ]
        · rw [pow_succ]
          exact (w461946 P.pt).mul_mem ih.2 hf
    have hzu : z = fun j => u j / u w277002 := by
      ext j
      simp only [hz]
      exact mul_div_mul_left _ _ hc
    have w405214 : aeval z ((g i).map (algebraMap (𝓞 k) k)) ≠ 0 := fun h => by
      rw [h, map_zero] at hi; exact absurd hi (by simp)
    have hgu : aeval u ((g i).map (algebraMap (𝓞 k) k)) =
        aeval z ((g i).map (algebraMap (𝓞 k) k)) * u w277002 ^ d i := by
      rw [hzu, w416151 (g i) (hd i) u (u w277002), div_mul_cancel₀ _ (pow_ne_zero _ w216412)]
    have w107972 : P.v080867 (w754557 V 0 (g i)) = aeval u ((g i).map (algebraMap (𝓞 k) k)) :=
      w666447 V P hP0 (g i)
    have w257125 : aeval u ((g i).map (algebraMap (𝓞 k) k)) ≠ 0 := by
      rw [hgu]
      exact mul_ne_zero w405214 (pow_ne_zero _ w216412)
    have w560045 : w754557 V 0 (g i) ≠ 0 := ((v294081.w603097 P).1 (w107972 ▸ w257125)).1
    have w718680 := w679712 i F P wp (hPs i) w560045
    rw [(w047276 _ (e i) (w986139 V hP0 (g i))).1, w107972, w487479, hgu, w000006, w487479,
      Real.log_pow, Real.log_mul (hnpos _ w405214).ne' (pow_pos (hnpos _ w216412) _).ne',
      Real.log_pow] at w718680
    have w617827 : 0 ≤ Real.log (wp.norm (aeval z ((g i).map (algebraMap (𝓞 k) k)))) := by
      apply Real.log_nonneg
      rw [← hn1]
      exact (w584583 w 1 _).2 (by rw [map_one]; exact hi)
    have w095579 : ∀ j, wp.norm (u j) ≤ wp.norm (u w277002) := by
      intro j
      have h := (w584583 w (c * u j) (c * u w277002)).2 (w055743 j (Finset.mem_univ _))
      have hcpos := hnpos c hc
      change wp.norm (c * u j) ≤ wp.norm (c * u w277002) at h
      rw [w000006, w000006] at h
      exact le_of_mul_le_mul_left h hcpos
    have hsup : (⨆ j, wp.norm (u j)) = wp.norm (u w277002) :=
      le_antisymm (ciSup_le w095579)
        (le_ciSup (f := fun j => wp.norm (u j)) (Set.finite_range _).bddAbove w277002)
    have hA' := ((hgen F P w239323).1 wp)
    change |w053395 F P wp - Real.log (⨆ j, wp.norm (u j))| ≤ _ at hA'
    rw [hsup] at hA'
    have w872062 := (abs_le.1 hA').2
    have w728137 : Real.log (wp.bound (w697783 ^ (e i * d i) * w788649 i)) ≤
        Real.log (wp.bound (∏ i, (w697783 ^ (e i * d i) * w788649 i))) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        w023175 (w697783 ^ (e i * d i) * w788649 i)]
      linarith [w736360 (∏ j ∈ Finset.univ.erase i, (w697783 ^ (e j * d j) * w788649 j))]
    rw [w023175, w210719] at w728137
    have key : ((e i * d i : ℕ) : ℝ) * w053395 F P wp ≤ ((e i * d i : ℕ) : ℝ) *
        (Real.log (wp.norm (u w277002)) + Real.log (wp.bound w697783)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have hcast : ((e i * d i : ℕ) : ℝ) = (e i : ℝ) * d i := by push_cast; ring
    rw [hcast] at key w728137 w718680
    have w213049 : 0 ≤ (e i : ℝ) * Real.log (wp.norm (aeval z ((g i).map (algebraMap (𝓞 k) k)))) :=
      mul_nonneg (Nat.cast_nonneg _) w617827
    change l F P wp ≤ _
    nlinarith [w718680, key, w728137, w213049]

end w439130.v875870
