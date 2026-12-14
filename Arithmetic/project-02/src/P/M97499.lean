import P.M52777
import P.M49752
import P.M26991

noncomputable section

namespace w439130.w893729.v240138

open CategoryTheory w285463 AlgebraicGeometry Polynomial IntermediateField v287062 IsLocalRing KaehlerDifferential
open w135607 (w056645 w189907)

variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}

theorem v688444 (hK : Scheme.w123865) {𝒳 : Scheme.{0}} [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) [IsProper t] {x : K}
    (j : Spec (.of (v911682 O x)) ⟶ 𝒳) [IsOpenImmersion j] {ι : v911682 O x →+* 𝒳.functionField}
    (g : genericPoint 𝒳 ∈ j.opensRange) (h : spec ι ≫ j = 𝒳.fromSpecStalk (genericPoint 𝒳)) {z : 𝒳} {m}
    (h1 : ι ⟨x, m⟩ ^ 2 ∈ w461946 z) (h2 : ∀ a, ι (algebraMap O _ a) ∈ w461946 z) : z ∈ j.opensRange := by
  refine w930632 hK t (isAffineOpen_opensRange j) g fun W hW => ?_
  have int : ∀ f, _root_.IsIntegral W f → f ∈ W := fun f hf => by
    obtain ⟨w, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hf
    exact w.2
  have h3 := int _ (IsIntegral.of_pow two_pos (isIntegral_algebraMap (x := (⟨_, hW _ h1⟩ : W))))
  let χ : integralClosure (Algebra.adjoin O {x}) K →+* 𝒳.functionField := ι
  let χ' := χ.comp (algebraMap (Algebra.adjoin O {x}) _)
  let φ : Algebra.adjoin O {x} →+* W := χ'.codRestrict W
    fun ⟨a, ha⟩ => by
      induction ha using Algebra.adjoin_induction with
      | mem y hy => obtain rfl : y = x := hy; exact h3
      | algebraMap a => exact hW _ (h2 a)
      | add y w h h' hy hw => exact (congrArg (· ∈ W) (map_add χ' ⟨y, h⟩ ⟨w, h'⟩)).mpr (add_mem hy hw)
      | mul y w h h' hy hw => exact (congrArg (· ∈ W) (map_mul χ' ⟨y, h⟩ ⟨w, h'⟩)).mpr (mul_mem hy hw)
  rintro _ ⟨g, a, rfl⟩
  have le : ⊤ ≤ j ⁻¹ᵁ j.opensRange := fun q _ => ⟨q, rfl⟩
  have e : j.appLE _ _ le ≫ (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom ι = 𝒳.presheaf.germ _ _ g := by
    have e1 : ∀ f : Spec _ ⟶ 𝒳, f = 𝒳.fromSpecStalk (genericPoint 𝒳) → ∀ h', f.appLE j.opensRange ⊤ h' ≫
        (Scheme.ΓSpecIso _).hom = 𝒳.presheaf.germ _ _ g := by
      rintro _ rfl h'
      rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app g, Category.assoc, Category.assoc, Category.assoc,
        ← Functor.map_comp_assoc, Subsingleton.elim (_ ≫ _ : _ ⟶ Opposite.op ⊤) (𝟙 _)]
      simp
    rw [← e1 _ h fun q _ => ⟨_, rfl⟩, ← Scheme.ΓSpecIso_naturality, ← Category.assoc, Scheme.Hom.appTop,
      Scheme.Hom.app_eq_appLE]
    exact congrArg (· ≫ _) (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _)
  rw [← e]
  exact int _ ((integralClosure.isIntegral _).map_of_comp_eq φ χ rfl)

theorem v847804 (hk : Scheme.w123865) (hB : w625153) (hS : w838211) (hC : v861911.w199437) [PerfectField F] {x y : K}
    {a a' : O[X]} {n : ℕ}
    (hK : w199692 F K) (hx : Transcendental F x) (hy : 2 * y ≠ 0) (h1 : w627415 O x a)
    (h2 : w627415 O x⁻¹ a') (hc : IsCoprime a' a'.derivative) (h3 : w056645 O x y n)
    (h4 : w056645 O x⁻¹ (y / x ^ 4) 0) (a0 : a.coeff 0 ∈ maximalIdeal O) (a1 : a.coeff 1 = 0)
    (H : ∀ (k : Type) [Field k] [Algebra O k], {c : k | aeval c a = 0 ∧ aeval c a.derivative = 0}.encard ≤ 1) :
    ∃ C : w285463 F, Nonempty (C.field ≃ₐ[F] K) ∧ w735501 C O n ∧ w630664 C O n := by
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
  have ga := Scheme.w683706.w809505 c1
  have gb := Scheme.w683706.w809505 w306810
  have la : ∀ z ∈ G.a.opensRange, ∀ b, ι b ∈ w461946 z := fun z hz b =>
    ((hk.sections O _ G.t _ ga).2.1 _).1 (w905775 b).1 z hz
  have lb : ∀ z ∈ G.b.opensRange, ∀ b, ι' b ∈ w461946 z := fun z hz b =>
    ((hk.sections O _ G.t _ gb).2.1 _).1 (w004264 b).1 z hz
  have w511153 : ∀ z ∉ G.a.opensRange, z ∈ G.b.opensRange := fun z => (G.cover.ge (Set.mem_univ z)).resolve_left
  have cc : ∀ a, ι' (algebraMap O _ a) = ι (algebraMap O _ a) := fun a => by
    rw [w997924, w693812, AlgHom.commutes, AlgHom.commutes]
  obtain ⟨u, hu⟩ : ∃ u, u = -ι ⟨x, m⟩ ^ 2 := ⟨_, rfl⟩
  have u0 : u ≠ 0 := hu ▸ neg_ne_zero.2 (pow_ne_zero 2 (right_ne_zero_of_mul_eq_one e1))
  have u1 : u⁻¹ = -ι' ⟨x⁻¹, m'⟩ ^ 2 := by rw [hu, eq_inv_of_mul_eq_one_left e1, inv_neg, inv_pow]
  have w026888 : ∀ z, z ∈ G.a.opensRange ↔ u ∈ w461946 z := fun z => ⟨fun h => hu ▸ neg_mem (pow_mem (la z h _) 2),
    fun h => by_contra fun hz => hz (v688444 hk G.t G.a ga w915672 (neg_mem_iff.1 (hu ▸ h)) fun a =>
      cc a ▸ lb z (w511153 z hz) _)⟩
  have ub : ∀ z, z ∈ G.b.opensRange ↔ u⁻¹ ∈ w461946 z := fun z => ⟨fun h => u1 ▸ neg_mem (pow_mem (lb z h _) 2),
    fun h => by_contra fun hz => hz (v688444 hk G.t G.b gb w688658 (neg_mem_iff.1 (u1 ▸ h)) fun a =>
      cc a ▸ la z (by_contra fun h' => hz (w511153 z h')) _)⟩
  have one : ∀ z : G.X, w784698 z 1 := fun z => ⟨one_ne_zero, one_mem _, by simp⟩
  rw [← hu] at w694113
  obtain ⟨c, w032096, w246440⟩ : ∃ c : G.X → G.X.functionField, (∀ z ∈ G.a.opensRange, c z = 1) ∧ ∀ z ∉ G.a.opensRange, c z = u :=
    ⟨fun z => if z ∈ G.a.opensRange then 1 else u, fun z h => if_pos h, fun z h => if_neg h⟩
  have w226739 : w440953 c := fun y => by
    by_cases hy : y ∈ G.a.opensRange
    · refine ⟨1, one_pos, 1, _, hy, isAffineOpen_opensRange _, fun z => ?_⟩
      by_cases hz : z ∈ G.a.opensRange
      · rw [w032096 z hz, one_pow, div_one]
        exact ⟨one_mem _, iff_of_true hz (one z)⟩
      · rw [w246440 z hz, pow_one, one_div]
        exact ⟨(ub z).1 (w511153 z hz), iff_of_false hz fun h => hz ((w026888 z).2 (inv_inv u ▸ h.2.2))⟩
    · refine ⟨1, one_pos, u, _, w511153 y hy, isAffineOpen_opensRange _, fun z => ?_⟩
      by_cases hz : z ∈ G.a.opensRange
      · rw [w032096 z hz, one_pow, div_one, ub]
        exact ⟨(w026888 z).1 hz, fun h => ⟨u0, (w026888 z).1 hz, h⟩, fun h => h.2.2⟩
      · rw [w246440 z hz, pow_one, div_self u0]
        exact ⟨one_mem _, iff_of_true (w511153 z hz) (one z)⟩
  obtain ⟨U, hU⟩ : ∃ U : G.X → G.X.Opens, ∀ y, y ∈ U y ∧ w290935 G.t (U y) (c y • θ) ∧ ∀ z ∈ U y,
      w784698 z (c y / c z) ∧ (¬(G.t.stalkMap z).hom.FormallySmooth → w449557 G.t (U y) (c y • θ) z n) := by
    refine ⟨fun z => if z ∈ G.a.opensRange then G.a.opensRange else G.b.opensRange, fun y => ?_⟩
    dsimp only
    split_ifs with hy
    · rw [w032096 y hy, one_smul]
      refine ⟨hy, c1, fun z hz => ⟨by rw [w032096 z hz, div_one]; exact one z, fun h => .inr fun b hb => ?_⟩⟩
      obtain ⟨r : PrimeSpectrum (v911682 O x), rfl⟩ := hz
      rw [w549434.w791993 G.t G.a G.w375495 r, hS _ _ δ hD h0 r.asIdeal] at h
      obtain ⟨s, hs, h5⟩ := w383179 r b hb
      exact h3 r (by simpa using h) s hs b h5
    · rw [w246440 y hy, ← w694113]
      refine ⟨w511153 y hy, w306810, fun z hz => ⟨?_, fun h => ?_⟩⟩
      · by_cases h : z ∈ G.a.opensRange
        · rw [w032096 z h, div_one]
          exact ⟨u0, (w026888 z).1 h, (ub z).1 hz⟩
        · rw [w246440 z h, div_self u0]
          exact one z
      · obtain ⟨r : PrimeSpectrum (v911682 O x⁻¹), rfl⟩ := hz
        obtain ⟨δ₁, w586492, w988487, -, w320304⟩ := h2.w107538
        rw [w549434.w791993 G.t G.b G.w771102 r, hS _ _ δ₁ w988487 w586492 r.asIdeal] at h
        obtain ⟨E'⟩ := w320304 r.asIdeal.ResidueField
        obtain ⟨w, w247127, w187560⟩ := E' ⟨IsScalarTower.toAlgHom O _ _, fun b =>
          Ideal.algebraMap_residueField_eq_zero.mpr (by_contra fun hb => h ⟨b, hb⟩)⟩
        obtain ⟨v, v', w573381⟩ := hc
        simpa [w247127, w187560] using congrArg (aeval w) w573381
  refine ⟨C, ⟨eK⟩, ⟨1, G.X, hI, G.t, _, U, θ, c, hM, w226739, hU⟩, 1, G.X, hI, G.t, _,
    fun z => if (G.t.stalkMap z).hom.FormallySmooth then 1 else n, U, θ, c, hM, fun y => ⟨(hU y).1, (hU y).2.1, ?_,
      fun z hz => ((hU y).2.2 z hz).1⟩, w226739, ResidueField O, _, spec (algebraMap O _), {spec φ.toRingHom ≫ G.a},
    fun p hp => Finset.mem_singleton.1 hp ▸ ⟨?_, w087246 ▸ w105579⟩, ?_⟩
  · dsimp only
    split_ifs with h
    exacts [.inl rfl, ((hU y).2.2 y (hU y).1).2 h]
  · rw [Category.assoc, G.w375495, ← Spec.map_comp]
    exact congrArg spec φ.comp_algebraMap
  · rw [Finset.sum_singleton, w087246]
    exact (if_neg w105579).ge

open NumberField w848704 w135607.w109552 in
open v287062.w380462 (w045111 w217001 w905492 w128266 w147174) in
theorem w647942 (g : w303889.w486896) (w287158 : w902588.w984841.w387482) (hb : w625153) (hj : v861911.w062785)
    (hr : v861911.v589840) (hc : v861911.w199437) (hs : v861911.v603435) : w776795 := by
  intro m m0
  obtain ⟨c, hm⟩ : ∃ c : ℕ, c = 5 ^ m := ⟨_, rfl⟩
  have c0 : c ≠ 0 := hm ▸ pow_ne_zero m (by norm_num)
  obtain ⟨w450000, w456038, w670006, w085402⟩ := w891457 (c : w045111)
  have a1 : (c : w045111) ∈ maximalIdeal w045111 ^ m := by
    rw [hm, Nat.cast_pow, Nat.cast_ofNat]
    exact Ideal.pow_mem_pow w128266 m
  have a2 := Ideal.pow_le_self m0.ne' a1
  have u : IsUnit (6 * (1 - (c : w045111) ^ 3) ^ 2) := .mul (by simpa using w905492 6 (by norm_num))
    ((isUnit_one_sub_self_of_mem_nonunits _ (Ideal.pow_mem_of_mem _ a2 3 three_pos)).pow 2)
  have q0 : w045111.subtype c ≠ 0 := by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr c0
  have sep : Squarefree ((A (c : w045111)).map w045111.subtype) := by
    rw [w440640]
    exact (v750069 (by simpa only [map_mul, map_pow, map_sub, map_one, map_ofNat] using u.map w045111.subtype)
      q0.isUnit).squarefree
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ := w909324 hb _ sep (by rw [w440640, w796762])
  have : CharZero K := algebraRat.charZero K
  have w253539 : y ≠ 0 := fun h => hd.2.2.2 (h ▸ zero_mem _)
  have w073250 := w824919 u
  have w355283 : IsUnit ((A (c : w045111)).coeff 8) := w670006 ▸ isUnit_one
  have sq := w147174 _ 8 w355283 sep
  rw [w038333 (f := w045111.subtype) Subtype.val_injective, w722952] at hdr
  obtain ⟨C, ⟨e⟩, hT, hD⟩ := v847804 g.w593544 hb (w663272 hr hc hs) hc hK hd.1 (mul_ne_zero two_ne_zero w253539)
    (w446475 hj w522247 ℚ K w045111 x y _ w217001 hd sq ⟨8, w355283⟩ (w595605 u))
    (w446475 hj w522247 ℚ K w045111 x⁻¹ (y / x ^ 4) _ w217001 hdr (Separable.squarefree w073250)
      ⟨0, w085402 ▸ isUnit_one⟩ (w617834 _ w073250)) w073250
    (w135607.w061679 (n := m) hj w522247 w217001 hd sq (w595605 u)
      (.inr ⟨w598701 u, fun h => q0 (by rw [← w450000, h, map_zero]), by rwa [w450000], w456038⟩))
    (w135607.w061679 hj w522247 w217001 hdr (Separable.squarefree w073250) (w617834 _ w073250) (.inl rfl))
    (by rwa [w450000]) w456038 fun k _ _ => Set.encard_le_one_iff.mpr fun a d h h' =>
      (v852754 u k a h.1 h.2).trans (v852754 u k d h'.1 h'.2).symm
  obtain ⟨l, w924829, hl⟩ := w839332.w803773 g.place
  have h3 := w897117 hb C K e hK _ hli hreg
  have h0 : ¬w459834 C (l.maximalIdeal.valuation ℚ).valuationSubring 0 := fun h => by
    obtain ⟨n, z, G, hG⟩ := w303889.w593938 g.w593544 ℚ C
    obtain ⟨K', _, _, _, _, j, P, w265582, gen, -, -, rat⟩ :=
      w303889.w021488 g.w593544 g.w897379 g.w196243 g.w647993 g.w790223 g.w719260 ℚ C n z G hG
    let ι : K →+* K' := j.comp e.symm.toRingEquiv.toRingHom
    have e2 : ι y ^ 2 = ι x ^ 8 - c * ι x ^ 6 - ι x ^ 2 + c := by
      rw [← map_pow, hd.2.2.1, w440640, map_natCast]
      simp [A]
    have top : adjoin w687479 {ι x, ι y} = ⊤ := by
      refine top_le_iff.mp (w265582.2.ge.trans (adjoin_le_iff.mpr ?_))
      rintro _ ⟨a, rfl⟩
      have h1 : Subfield.closure (Set.range (algebraMap ℚ K) ∪ {x, y}) ≤
          (adjoin w687479 {ι x, ι y}).toSubfield.comap ι := Subfield.closure_le.mpr (by
        rintro _ (⟨q, rfl⟩ | rfl | rfl)
        · simp
        · exact subset_adjoin w687479 {ι _, ι y} (by simp)
        · exact subset_adjoin w687479 {ι x, ι _} (by simp))
      rw [show j a = ι (e a) by simp [ι]]
      exact h1 (hd.2.1.ge (IntermediateField.mem_top (x := e a)))
    obtain ⟨D, hD⟩ := g.w482450.w348956 w687479 K' (ι x) fun b hc => by
      obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 8 - c * b ^ 6 - b ^ 2 + c) two_pos
      have h1 : ι y ^ 2 = algebraMap w687479 K' c' ^ 2 := by
        rw [e2, ← map_pow _ c', hc', hc]
        simp
      obtain ⟨w, hw, -⟩ := w902588.w030724.w059386 (k := w687479) (F := K')
      have h2 : adjoin w687479 {ι x, ι y} ≤ ⊥ := adjoin_le_iff.mpr (by
        rintro _ (rfl | rfl)
        · exact hc ▸ IntermediateField.algebraMap_mem _ b
        · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h <;> rw [h]
          exacts [IntermediateField.algebraMap_mem _ c', neg_mem (IntermediateField.algebraMap_mem ⊥ c')])
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp (h2 (top.ge (IntermediateField.mem_top (x := w))))
      exact hw (isAlgebraic_algebraMap a)
    have w949345 : P.v542217 ℚ (ι x) := (rat _).mpr ⟨_, rfl⟩
    exact w121659 g.w482450 w287158 g.val g.place P ⟨ι x, D, hD⟩ l top
      ((map_ne_zero ι).mpr w253539) c0 (hm ▸ dvd_pow_self 5 m0.ne') e2 w949345 w924829
      (w303889.w916066 g.w482450 g.w593544 g.w897379 g.w961102 g.w866907 ℚ K' C j w265582 n P _ l 0 (by omega) rat w949345 h)
  refine ⟨C, l.maximalIdeal, h3, Order.one_le_iff_ne_zero.mp (le_iInf₂ fun ν hν => ?_), hl ▸ hT, hl ▸ hD⟩
  exact Nat.one_le_cast.mpr (Nat.pos_of_ne_zero fun h => h0 (h ▸ hν))

theorem w688782 (h : w776795) : w914504 :=
  have ⟨C, l, h1, _, _, h2⟩ := h 2 two_pos
  ⟨C, l, h1, h2⟩

end w439130.w893729.v240138
