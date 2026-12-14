import P.M14091
import P.M29029
import P.M75167

noncomputable section

namespace w439130.w893729.w135607

open CategoryTheory w285463 AlgebraicGeometry Polynomial IntermediateField v287062 IsLocalRing KaehlerDifferential

variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}

def w056645 (O : ValuationSubring F) (x y : K) (n : ℕ) : Prop := ∃ (δ : Derivation O (v911682 O x) (v911682 O x))
  (h : x ∈ v911682 O x), (δ ⟨x, h⟩ : K) = -(2 * y) ∧ w251316 δ ∧ w300133 δ ∧ ∀ q : PrimeSpectrum (v911682 O x),
    (∀ b, δ b ∈ q.asIdeal) → ∀ s ∉ q.asIdeal,
      ∀ c : O, s * algebraMap O _ c ∈ Ideal.span (Set.range δ) → c ∈ maximalIdeal O ^ n

open w446475 in
theorem w061679 (w513829 : v861911.w062785) (hR : w726295) [IsDiscreteValuationRing O] {x y : K} {a : O[X]}
    {n : ℕ} (h2 : IsUnit (2 : O)) (hd : w341705 x y (a.map O.subtype)) (hsq : Squarefree a)
    (hU : Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, a.derivative}))
    (H : n = 0 ∨ .X ∈ Ideal.span {a, a.derivative} ∧ a.coeff 0 ≠ 0 ∧ a.coeff 0 ∈ maximalIdeal O ^ n ∧ a.coeff 1 = 0) :
    w056645 O x y n := by
  have hrep := fun z => hR F K O x y a h2 hd hsq z
  obtain ⟨hx, -, hy2, hy⟩ := hd
  obtain ⟨δ, hδ⟩ := w513829 O (v911682 O x) 1 (w063158 hrep hx hy hy2)
  have hs := v735193 (a := a) hrep hδ h2
  have w223984 : v225910 hrep ∈ Ideal.span (Set.range δ) := hs ▸ Ideal.subset_span (by simp)
  have y2 : aeval (w902835 hrep) a.derivative ∈ Ideal.span (Set.range δ) := hs ▸ Ideal.subset_span (by simp)
  refine ⟨δ, (w902835 hrep).2, congrArg Subtype.val (w381445 (a := a) hrep hδ), ⟨1, _, hδ⟩, ?_, fun q hq s hsq c hc => ?_⟩
  · unfold w300133
    rw [hs]
    exact v597120 hrep hx hy hy2 hU
  obtain rfl | ⟨hX, a0, a1, a2⟩ := H
  · simp
  have le : Ideal.span (Set.range δ) ≤ q.asIdeal := Ideal.span_le.mpr (by rintro _ ⟨b, rfl⟩; exact hq b)
  have w087246 : aeval (w902835 hrep) a ∈ q.asIdeal := w676828 hrep hy2 ▸ Ideal.pow_mem_of_mem _ (le w223984) 2 two_pos
  have w105579 : w902835 hrep ∈ q.asIdeal := by
    obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.mp hX
    rw [← aeval_X (R := O) (w902835 hrep), ← e, map_add, map_mul, map_mul]
    exact add_mem (Ideal.mul_mem_left _ _ w087246) (Ideal.mul_mem_left _ _ (le y2))
  have w358612 (p : O[X]) : aeval (w902835 hrep) p ∈ q.asIdeal ↔ p.coeff 0 ∈ q.asIdeal.comap (algebraMap O _) := by
    conv_lhs => rw [← p.X_mul_divX_add, map_add, map_mul, aeval_X, aeval_C]
    exact Ideal.add_mem_iff_right _ (Ideal.mul_mem_right _ _ w105579)
  have w862949 : q.asIdeal.comap (algebraMap O _) = maximalIdeal O :=
    eq_maximalIdeal (Ideal.IsPrime.isMaximal inferInstance fun h => a0 (h.le ((w358612 a).mp w087246)))
  have hφ : (MvPolynomial.aeval 0 : MvPolynomial (Fin 2) O →ₐ[O] O ⧸ maximalIdeal O ^ n) (rel a) = 0 := by
    rw [rel, map_sub, map_pow, ← aeval_algHom_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X, Pi.zero_apply,
      Pi.zero_apply, ← coeff_zero_eq_aeval_zero', Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr a1]
    simp
  have w143137 : w530200 hrep hx hy hy2 _ hφ (v225910 hrep) = 0 := by rw [w508152 hrep, w134696, MvPolynomial.aeval_X]; rfl
  have w864767 : w530200 hrep hx hy hy2 _ hφ (w902835 hrep) = 0 := by rw [w204878 hrep, w134696, MvPolynomial.aeval_X]; rfl
  generalize w530200 hrep hx hy hy2 _ hφ = φ at w143137 w864767
  have w431529 (p : O[X]) : φ (aeval (w902835 hrep) p) = algebraMap O _ (p.coeff 0) := by
    rw [← aeval_algHom_apply, w864767, coeff_zero_eq_aeval_zero']
  obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.mp (hs ▸ hc)
  obtain ⟨p, p', rfl⟩ := rep hrep s
  have p0 : IsUnit (p.coeff 0) := by
    by_contra h
    exact hsq (add_mem ((w358612 p).mpr (w862949.ge h)) (Ideal.mul_mem_left _ _ (le w223984)))
  have := congrArg φ e
  simp only [map_add, map_mul, w143137, w431529, coeff_derivative, zero_add, a2, map_zero, mul_zero, zero_mul, add_zero,
    AlgHom.commutes] at this
  rw [← map_mul, eq_comm, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] at this
  exact (Ideal.unit_mul_mem_iff_mem _ p0).mp this

theorem v847804 (hB : w625153) (hS : w838211) (hC : v861911.w199437) [PerfectField F] {x y : K} {a a' : O[X]} {n : ℕ}
    (hK : w199692 F K) (hx : Transcendental F x) (hy : 2 * y ≠ 0) (h1 : w627415 O x a)
    (h2 : w627415 O x⁻¹ a') (hc : IsCoprime a' a'.derivative) (h3 : w056645 O x y n)
    (h4 : w056645 O x⁻¹ (y / x ^ 4) 0) (a0 : a.coeff 0 ∈ maximalIdeal O) (a1 : a.coeff 1 = 0)
    (H : ∀ (k : Type) [Field k] [Algebra O k], {c : k | aeval c a = 0 ∧ aeval c a.derivative = 0}.encard ≤ 1) :
    ∃ C : w285463 F, Nonempty (C.field ≃ₐ[F] K) ∧ (0 < n → w111095 C O (1 / n)) ∧ w256513 C O n := by
  classical
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx isAlgebraic_zero
  obtain ⟨G⟩ := hB.w113344 O K x hx0
  obtain ⟨G', i, hi⟩ := hB.w996662 F K O x G hx0
  obtain ⟨C, e, he, ⟨eK⟩, -⟩ := hB.w567347 F K x G' hK hx
  have hI := w549434.v950772 O K x G
  have w031074 : IsProper G.t := (hB.w387956 O K x G hx0).1 (by
    rintro ψ (rfl | rfl)
    exacts [h1.fin, h2.fin])
  have w418967 : GeometricallyReduced G.t := w549434.w468206 O K x G (by
    rintro ψ (rfl | rfl) k _ _
    exacts [h1.red k, h2.red k])
  have hpb : IsPullback (e.hom ≫ i) C.hom G.t (Spec.map (CommRingCat.ofHom O.subtype)) := by
    have h0 : IsPullback e.hom C.hom G'.t (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp [he]⟩
    simpa using h0.paste_horiz hi
  have hM : w521055 C O 1 G.t (e.hom ≫ i) := by
    refine ⟨w031074, w418967, hpb, w549434.w961102 F K O x a a' (w680973 hC) h1 h2 G, fun k _ s => ?_⟩
    obtain ⟨φ, rfl⟩ := Spec.map_surjective s
    let := φ.hom.toAlgebra
    exact (w549434.v655071 F K O x a a' hS h1 h2 hc G k).trans_le (H k)
  have := G.w745998
  have := G.w666647
  obtain ⟨δ, m, d, hD, hN, h3⟩ := h3
  obtain ⟨δ', m', d', hD', hN', -⟩ := h4
  have d0 : δ ⟨x, m⟩ ≠ 0 := fun h => hy (neg_eq_zero.1 (d.symm.trans (congrArg Subtype.val h)))
  have w396367 : (δ' ⟨x⁻¹, m'⟩ : K) * x ^ 4 = δ ⟨x, m⟩ := by rw [d, d']; field_simp
  have h0 : δ ≠ 0 := fun h => d0 (by simp [h])
  have hT (hn : 0 < n) : w111095 C O (1 / n) := by
    refine ⟨1, G.X, hI, G.t, _, fun z => if (G.t.stalkMap z).hom.FormallySmooth then 1 else n, hM,
      fun z => by dsimp only; split_ifs <;> omega, fun y => ?_, fun k _ o T hT => ?_⟩
    · rcases G.cover.ge (Set.mem_univ y) with hy | hy
      · obtain ⟨θ, hθ⟩ := w122520.w481707 hS hC ⟨δ, h0, hD, hN, h3⟩ G.t G.a G.w375495
        exact ⟨_, θ, hy, hθ⟩
      · obtain ⟨θ, hθ⟩ := w122520.w481707 hS hC (w122520.w835200 h2 hc n) G.t G.b G.w771102
        exact ⟨_, θ, hy, hθ⟩
    · have h4 : (T.card : ℝ) ≤ 1 := by
        have : (T : Set (Spec (.of k) ⟶ G.X)).encard ≤ (1 : ℕ) :=
          le_trans (Set.encard_le_encard fun p hp => hT p hp) (hM.2.2.2.2 k o)
        rw [Set.encard_coe_eq_coe_finsetCard] at this
        exact_mod_cast this
      dsimp only
      rw [Finset.sum_congr rfl fun p hp => by rw [if_neg (hT p hp).2], Finset.sum_const, nsmul_eq_mul]
      exact mul_le_of_le_one_left (by positivity) h4
  obtain ⟨θ, ι, c1, c2, w915672, w905775, w383179⟩ := w189907 hC G.t G.a δ G.w375495 h0 hD hN
  obtain ⟨θ', ι', w306810, -, w688658, w004264, -⟩ := w189907 hC G.t G.b δ' G.w771102
    (fun h => d0 (Subtype.ext (by simp [← w396367, h]))) hD' hN'
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (G.meet.lift _ _ (w915672.trans w688658.symm))
  have w997924 := G.meet.lift_fst _ _ (w915672.trans w688658.symm)
  have w693812 := G.meet.lift_snd _ _ (w915672.trans w688658.symm)
  rw [← hψ, ← Spec.map_comp, Spec.map_inj] at w997924 w693812
  replace w997924 : ∀ b, ι b = ψ.hom (Subalgebra.inclusion le_sup_left b) := fun b => (congrArg (·.hom b) w997924).symm
  replace w693812 : ∀ b, ι' b = ψ.hom (Subalgebra.inclusion le_sup_right b) := fun b => (congrArg (·.hom b) w693812).symm
  have e1 : ι' ⟨x⁻¹, m'⟩ * ι ⟨x, m⟩ = 1 := by
    rw [w997924, w693812, ← map_mul, ← map_one ψ.hom]
    exact congrArg _ (Subtype.ext (inv_mul_cancel₀ hx0))
  have e2 : ι' (δ' ⟨x⁻¹, m'⟩) * ι ⟨x, m⟩ ^ 4 = ι (δ ⟨x, m⟩) := by
    rw [w997924, w997924, w693812, ← map_pow, ← map_mul]
    exact congrArg _ (Subtype.ext w396367)
  have w694113 : θ' = -ι ⟨x, m⟩ ^ 2 • θ := by
    have h := congrArg (D (Base G.t) _) e1
    rw [Derivation.leibniz, (w905775 _).2, (w004264 _).2, Derivation.map_one_eq_zero, smul_smul, smul_smul,
      add_eq_zero_iff_neg_eq] at h
    refine smul_right_injective _ ((map_ne_zero_iff ι c2).2 d0) ?_
    calc ι (δ ⟨x, m⟩) • θ' = ι ⟨x, m⟩ ^ 3 • (ι ⟨x, m⟩ * ι' (δ' ⟨x⁻¹, m'⟩)) • θ' := by
          rw [smul_smul, ← e2]; congr 1; ring
      _ = ι (δ ⟨x, m⟩) • -ι ⟨x, m⟩ ^ 2 • θ := by
          rw [← h, ← neg_smul, smul_smul, smul_smul]
          congr 1
          linear_combination -(ι ⟨x, m⟩ ^ 2 * ι (δ ⟨x, m⟩)) * e1
  obtain ⟨δ₀, w085608, w900527, -, w331580⟩ := h1.w107538
  obtain ⟨E⟩ := w331580 (ResidueField O)
  obtain ⟨φ, hφ⟩ := E.symm ⟨0, by rw [← coeff_zero_eq_aeval_zero']; exact (residue_eq_zero_iff _).2 a0, by
    rw [← coeff_zero_eq_aeval_zero', coeff_derivative, zero_add, a1, zero_mul, map_zero]⟩
  obtain ⟨q, hq⟩ : ∃ q : PrimeSpectrum (v911682 O x), q = .comap φ.toRingHom (closedPoint _) := ⟨_, rfl⟩
  have w087246 : (spec φ.toRingHom ≫ G.a) (closedPoint _) = G.a q := by rw [hq]; rfl
  have w105579 : ¬(G.t.stalkMap (G.a q)).hom.FormallySmooth := by
    rw [w549434.w791993 G.t G.a G.w375495 q, hS _ _ δ₀ w900527 w085608 q.asIdeal]
    rintro ⟨b, hb⟩
    refine hb ?_
    rw [hq]
    exact Ideal.mem_comap.2 ((hφ b).symm ▸ zero_mem _ : φ (δ₀ b) ∈ _)
  have w358612 : G.a q ∈ G.a.opensRange := ⟨q, rfl⟩
  refine ⟨C, ⟨eK⟩, hT, 1, G.X, hI, G.t, _, fun z => if z = G.a q then n else 1,
    fun z => if z ∈ G.a.opensRange then G.a.opensRange else G.b.opensRange, θ,
    fun z => if z ∈ G.a.opensRange then 1 else -ι ⟨x, m⟩ ^ 2, hM, fun z => ?_, ResidueField O, _,
    spec (algebraMap O _), 1, 1, fun _ => spec φ.toRingHom ≫ G.a, fun _ => 1, fun _ _ => 1,
    fun _ => ⟨?_, w087246 ▸ w105579⟩, fun _ z => ?_, fun _ _ => ?_, linearIndependent_unique_iff.2 one_ne_zero, ?_⟩
  · dsimp only
    by_cases hz : z ∈ G.a.opensRange
    · rw [if_pos hz, if_pos hz, one_smul]
      refine ⟨hz, c1, ?_⟩
      split_ifs with h
      · rw [w549434.w791993 G.t G.a G.w375495 q, hS _ _ δ hD h0 q.asIdeal] at w105579
        refine .inr fun c hc => ?_
        obtain ⟨s, hs, h5⟩ := w383179 q c (h ▸ hc)
        exact h3 q (by simpa using w105579) s hs c h5
      · exact .inl rfl
    · rw [if_neg hz, if_neg hz, if_neg fun h : z = G.a q => hz (h ▸ w358612), ← w694113]
      exact ⟨(G.cover.ge (Set.mem_univ z)).resolve_left hz, w306810, .inl rfl⟩
  · rw [Category.assoc, G.w375495, ← Spec.map_comp]
    exact congrArg spec φ.comp_algebraMap
  · dsimp only
    split_ifs
    · simpa using (w905775 1).1
    · convert (w004264 (⟨x⁻¹, m'⟩ ^ 4)).1 using 1
      rw [map_pow, eq_inv_of_mul_eq_one_left e1]
      ring
  · dsimp only
    rw [w087246, if_pos w358612, one_pow, div_one]
    exact ⟨1, map_one _, map_one _⟩
  · simp only [w087246, if_true, Finset.univ_unique, Finset.sum_singleton, le_refl]

open v287062.w380462 (w045111 w217001 w128266 w147174) in
theorem w162429 (pl : v010040.w110534) (hb : w625153) (hj : v861911.w062785) (hr : v861911.v589840)
    (hc : v861911.w199437) (hs : v861911.v603435) : w881187 := by
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ := w909324 hb (w122520.A.map w045111.subtype)
    w122520.w551156.squarefree (by rw [w122520.w465936.natDegree_map, w122520.w796762])
  have : CharZero K := algebraRat.charZero K
  have w073250 : IsCoprime w122520.A.reverse w122520.A.reverse.derivative := w122520.w722952 ▸ w122520.w824919
  have w355283 : IsUnit (w122520.A.coeff 8) := w122520.w868551 ▸ isUnit_one
  have sq := w147174 _ 8 w355283 w122520.w551156.squarefree
  have a1 : w122520.A.coeff 0 ∈ maximalIdeal w045111 ^ 2 := by
    rw [w122520.w386520, show (25 : w045111) = 5 ^ 2 by norm_num]
    exact Ideal.pow_mem_pow w128266 2
  have a0 : w122520.A.coeff 0 ≠ 0 := fun h => by
    have := congrArg w045111.subtype (w122520.w386520 ▸ h)
    rw [map_ofNat, map_zero] at this
    norm_num at this
  rw [w038333 (f := w045111.subtype) Subtype.val_injective w122520.A] at hdr
  obtain ⟨C, ⟨e⟩, -, hT⟩ := w135607.v847804 hb (w663272 hr hc hs) hc hK hd.1
    (mul_ne_zero two_ne_zero fun h : y = 0 => hd.2.2.2 (h ▸ zero_mem _))
    (w446475 hj w522247 ℚ K w045111 x y w122520.A w217001 hd sq ⟨8, w355283⟩ w122520.w595605)
    (w446475 hj w522247 ℚ K w045111 x⁻¹ (y / x ^ 4) w122520.A.reverse w217001 hdr (Separable.squarefree w073250)
      ⟨0, by rw [w122520.w722952, w122520.w995974]; exact isUnit_one⟩ (w617834 _ w073250)) w073250
    (w135607.w061679 hj w522247 w217001 hd sq w122520.w595605 (.inr ⟨w122520.w598701, a0, a1, w122520.w763953⟩))
    (w135607.w061679 hj w522247 w217001 hdr (Separable.squarefree w073250) (w617834 _ w073250) (.inl rfl))
    (Ideal.pow_le_self two_ne_zero a1) w122520.w763953 fun k _ _ => Set.encard_le_one_iff.mpr fun c d h h' =>
      (w122520.v852754 k c h.1 h.2).trans (w122520.v852754 k d h'.1 h'.2).symm
  obtain ⟨l, -, hl⟩ := w839332.w803773 pl
  exact ⟨C, l.maximalIdeal, w897117 hb C K e hK _ hli hreg, hl ▸ hT⟩

end w439130.w893729.w135607
