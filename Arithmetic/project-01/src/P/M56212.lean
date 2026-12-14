import P.M73450

namespace E291425
open IntermediateField WithZero
variable {k Φ : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [w030724 k Φ]

section Helpers
open IsDedekindDomain
omit [IsAlgClosed k] [CharZero k]

omit [w030724 k Φ] in
theorem w091061 [Algebra.EssFiniteType k Φ] (h : Algebra.trdeg k Φ ≤ 1) {t : Φ}
    (ht : Transcendental k t) : FiniteDimensional k⟮t⟯ Φ := by
  have h1 := (((algebraicIndependent_unique_type_iff (x := fun _ : Unit => t)).2
    ht).isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using h)).isAlgebraic_field
  rw [Set.range_const] at h1
  have : Algebra.EssFiniteType k⟮t⟯ Φ := .of_comp k _ _
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

open scoped algebraAdjoinAdjoin in
theorem w230711 : Algebra.EssFiniteType k Φ ∧ Algebra.trdeg k Φ ≤ 1 := by
  obtain ⟨t, -, _⟩ := w030724.out (k := k) (Φ := Φ)
  have : Algebra.EssFiniteType k k⟮t⟯ := essFiniteType_iff.2 ⟨{t}, by simp⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k {t}) Φ := .trans _ k⟮t⟯ Φ
  exact ⟨.comp k k⟮t⟯ Φ, by simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk k ({t} : Set Φ)⟩

omit [w030724 k Φ]

theorem w390921 (t : Φ) : IsPrincipalIdealRing (Algebra.adjoin k {t}) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact .of_surjective _ (Polynomial.aeval t).rangeRestrict_surjective

theorem v830809 {R : Type} [CommRing R] [Algebra R Φ] (O : ValuationSubring Φ)
    (h : ∀ r, algebraMap R Φ r ∈ O) {u : Φ} (hu : IsIntegral R u) : u ∈ O := by
  let _ := ((algebraMap R Φ).codRestrict O h).toAlgebra
  have : IsScalarTower R O Φ := .of_algebraMap_eq fun _ => rfl
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hu.tower_top (A := O))
  exact y.2

theorem w256660 (O : ValuationSubring Φ) (hk : ∀ c : k, algebraMap k Φ c ∈ O) {t : Φ}
    (ht : t ∈ O) (r : Algebra.adjoin k {t}) : algebraMap _ Φ r ∈ O :=
  Algebra.adjoin_le (S := ⟨O.toSubring.toSubsemiring, hk⟩) (Set.singleton_subset_iff.2 ht) r.2

theorem w635569 {B : Type} [CommRing B] [IsDedekindDomain B] [Algebra B Φ] [IsFractionRing B Φ]
    (O : ValuationSubring Φ) (hB : ∀ b, algebraMap B Φ b ∈ O) (hO : O ≠ ⊤) :
    ∃ P : HeightOneSpectrum B, ∀ u, u ∈ O ↔ P.valuation Φ u ≤ 1 := by
  let I := (IsLocalRing.maximalIdeal O).comap ((algebraMap B Φ).codRestrict O hB)
  have hI : ∀ b, b ∈ I ↔ O.valuation (algebraMap B Φ b) < 1 := fun b =>
    O.valuation_lt_one_iff ⟨_, hB b⟩
  have hd : ∀ n d u, d ∉ I → u * algebraMap B Φ d = algebraMap B Φ n →
      O.valuation u = O.valuation (algebraMap B Φ n) := fun n d u hd e => by
    rw [← e, map_mul, le_antisymm ((O.valuation_le_one_iff _).2 (hB d))
      (not_lt.1 ((hI d).not.1 hd)), mul_one]
  let P : HeightOneSpectrum B := ⟨I, Ideal.comap_isPrime _ _, fun h0 => hO (eq_top_iff.2 fun u _ => by
    obtain ⟨⟨n, d⟩, e⟩ := IsLocalization.surj (nonZeroDivisors B) u
    rw [← O.valuation_le_one_iff, hd n d u (h0 ▸ nonZeroDivisors.ne_zero d.2) e]
    exact (O.valuation_le_one_iff _).2 (hB n))⟩
  refine ⟨P, fun u => ⟨fun hu => not_lt.1 fun h => ?_, fun h => ?_⟩⟩
  · have h1 : P.valuation Φ u⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h
    obtain ⟨n, d, e⟩ := P.exists_primeCompl_mul_eq_of_integer _ h1.le
    have h2 : n ∈ I := (P.valuation_lt_one_iff_mem (K := Φ) n).1 (by
      change P.valuation Φ (algebraMap B Φ n) < 1
      rwa [← e, map_mul, P.valuation_eq_one_iff_notMem.2 d.2, mul_one])
    rw [hI, ← hd n d _ d.2 e, map_inv₀, inv_lt_one₀ (by
      rw [Valuation.pos_iff]; rintro rfl; simp at h)] at h2
    exact h2.not_ge ((O.valuation_le_one_iff u).2 hu)
  · obtain ⟨n, d, e⟩ := P.exists_primeCompl_mul_eq_of_integer _ h
    rw [← O.valuation_le_one_iff, hd n d u d.2 e]
    exact (O.valuation_le_one_iff _).2 (hB n)

noncomputable def v404666 {B : Type} [CommRing B] [IsDedekindDomain B] [Algebra B Φ]
    [IsFractionRing B Φ] (h : ∀ c : k, algebraMap k Φ c ∈ (algebraMap B Φ).range)
    (P : HeightOneSpectrum B) : w877358 k Φ where
  val := P.valuation Φ
  surj := P.valuation_surjective Φ
  const c hc := by
    have h1 : ∀ c, P.valuation Φ (algebraMap k Φ c) ≤ 1 := fun c =>
      let ⟨b, hb⟩ := h c; hb ▸ P.valuation_le_one b
    have h2 := h1 c⁻¹
    rw [map_inv₀, map_inv₀, inv_le_one₀ (by simpa [Valuation.pos_iff] using hc)] at h2
    exact le_antisymm (h1 c) h2

theorem w509576 (t : Φ) (c : k) :
    algebraMap k Φ c ∈ (algebraMap (integralClosure (Algebra.adjoin k {t}) Φ) Φ).range :=
  ⟨⟨_, isIntegral_algebraMap (x := algebraMap k (Algebra.adjoin k {t}) c)⟩, rfl⟩

theorem w877358.w589085 {L : Type} [Field L] [Algebra k L] (φ : Φ →+* L) (v : w877358 k Φ)
    (w : w877358 k L) (h : ∀ u, v.w961495 u 0 → w.w961495 (φ u) 0) (u : Φ) :
    w.v121985 (φ u) = w.v121985 (φ v.w405995) * v.v121985 u := by
  by_cases hu : u = 0
  · simp [hu]
  have h0 := zpow_ne_zero (v.v121985 u) v.w366030
  have h1 : v.v121985 (u / v.w405995 ^ v.v121985 u) = 0 := by simp [v.w620740 hu h0]
  have h2 := div_ne_zero hu h0
  have h3 := (w.v364476 ((map_ne_zero φ).2 h2)).1 (h _ ((v.v364476 h2).2 h1.ge))
  have h4 := (w.v364476 ((map_ne_zero φ).2 (inv_ne_zero h2))).1
    (h _ ((v.v364476 (inv_ne_zero h2)).2 (by rw [v.w926864, h1, neg_zero])))
  rw [map_inv₀, w.w926864] at h4
  rw [map_div₀, w.w620740 ((map_ne_zero φ).2 hu) ((map_ne_zero φ).2 h0), map_zpow₀,
    w.w674486] at h3 h4
  linarith

theorem w877358.w255234 {v w : w877358 k Φ} (h : ∀ u, v.w961495 u 0 → w.w961495 u 0) : v = w := by
  have h1 : ∀ u, w.v121985 u = w.v121985 v.w405995 * v.v121985 u := v.w589085 (RingHom.id Φ) w h
  have h2 := Int.eq_one_of_mul_eq_one_right ((w.v364476 v.w366030).1
    (h _ ((v.v364476 v.w366030).2 (by simp)))) ((h1 w.w405995).symm.trans w.w732602)
  refine w877358.ext (Valuation.ext fun u => ?_)
  by_cases hu : u = 0
  · simp [hu]
  · rw [v.v994837 hu, w.v994837 hu, h1, h2, one_mul]

theorem w877358.w255450 (v : w877358 k Φ) {B : Type} [CommRing B] [IsDedekindDomain B] [Algebra B Φ]
    [IsFractionRing B Φ] (h : ∀ c : k, algebraMap k Φ c ∈ (algebraMap B Φ).range)
    (hB : ∀ b, v.w961495 (algebraMap B Φ b) 0) : ∃ P, v = v404666 h P := by
  obtain ⟨P, hP⟩ := w635569 v.val.valuationSubring (fun b => v.w000389.1 (hB b)) fun h0 => by
    simpa using (v.v364476 (inv_ne_zero v.w366030)).1 (v.w000389.2 (h0.ge trivial))
  exact ⟨P, w877358.w255234 fun u hu => (w877358.w000389 _).2 ((hP u).1 (v.w000389.1 hu))⟩

theorem w877358.w311891 (v : w877358 k Φ) {t u : Φ} (w573381 : v.w961495 t 0)
    (hu : IsIntegral (Algebra.adjoin k {t}) u) : v.w961495 u 0 :=
  v.w000389.2 (v830809 v.val.valuationSubring
    (w256660 _ (fun c => v.w000389.1 (v.w133803 c)) (v.w000389.1 w573381)) hu)

end Helpers

theorem w084198 {t : Φ} (ht : Transcendental k t) : FiniteDimensional k⟮t⟯ Φ :=
  have := (w230711 (k := k) (Φ := Φ)).1
  w091061 w230711.2 ht

theorem v625252 {t : Φ} (ht : Transcendental k t) : 0 < v957260 k t :=
  have := w084198 ht
  Module.finrank_pos

omit [CharZero k] [w030724 k Φ] in
theorem v941678 {t : Φ} : Transcendental k t ↔ ∀ c : k, t ≠ algebraMap k Φ c :=
  ⟨fun h c e => h (e ▸ isAlgebraic_algebraMap c), fun h ht =>
    let ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k t
      (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible ht.isIntegral))
    h c hc.symm⟩

omit [w030724 k Φ] in
theorem w516001 {ι : Type} [Finite ι] (y : ι → Φ) (hy : adjoin k (Set.range y) = ⊤)
    (h : Algebra.trdeg k Φ ≤ 1) {t : Φ} (ht : Transcendental k t) : w030724 k Φ :=
  have : Algebra.EssFiniteType k Φ := fg_top_iff.1 (hy ▸ fg_adjoin_of_finite (Set.finite_range y))
  ⟨t, ht, w091061 h ht⟩

open scoped algebraAdjoinAdjoin in
theorem w071320 {t : Φ} (ht : Transcendental k t) :
    IsDedekindDomain (integralClosure (Algebra.adjoin k {t}) Φ) ∧
      IsFractionRing (integralClosure (Algebra.adjoin k {t}) Φ) Φ ∧
        Module.Finite (Algebra.adjoin k {t}) (integralClosure (Algebra.adjoin k {t}) Φ) :=
  have := w084198 ht
  have := w390921 (k := k) t
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  ⟨integralClosure.isDedekindDomain _ k⟮t⟯ Φ,
    integralClosure.isFractionRing_of_finite_extension k⟮t⟯ Φ, IsIntegralClosure.finite _ k⟮t⟯ Φ _⟩

theorem w718779 (O : ValuationSubring Φ) (hk : ∀ c : k, algebraMap k Φ c ∈ O) (hO : O ≠ ⊤) :
    ∃ v : w877358 k Φ, ∀ u, u ∈ O ↔ v.w961495 u 0 := by
  obtain ⟨t, ht, hm⟩ : ∃ t : Φ, Transcendental k t ∧ t ∈ O := by
    obtain ⟨t, ht, -⟩ := w030724.out (k := k) (Φ := Φ)
    exact (O.mem_or_inv_mem t).elim (fun h => ⟨t, ht, h⟩) fun h =>
      ⟨_, fun h' => ht (IsAlgebraic.inv_iff.1 h'), h⟩
  obtain ⟨_, _, -⟩ := w071320 ht
  obtain ⟨P, hP⟩ := w635569 (B := integralClosure (Algebra.adjoin k {t}) Φ) O
    (fun b => v830809 O (w256660 O hk hm) b.2) hO
  exact ⟨v404666 (w509576 t) P, fun u => (hP u).trans (w877358.w000389 (v404666 _ P)).symm⟩

theorem w877358.v561332 {v w : w877358 k Φ} (h : ∀ u, v.w961495 u 0 → w.w961495 u 0) : v = w := w877358.w255234 h

theorem w877358.w280025 (v : w877358 k Φ) {u : Φ} (hu : v.w961495 u 0) : ∃ c : k, v.w961495 (u - algebraMap k Φ c) 1 := by
  by_contra! h
  have ht : Transcendental k u := v941678.2 fun c e => h c (by simp [e])
  obtain ⟨_, _, _⟩ := w071320 ht
  obtain ⟨P, hP⟩ := v.w255450 (w509576 u) fun b => v.w311891 hu b.2
  obtain ⟨⟨r, hr⟩, h1, h2⟩ := (Submodule.ne_bot_iff _).1
    (mt (Ideal.eq_bot_of_comap_eq_bot (R := Algebra.adjoin k {u})) P.ne_bot)
  have h3 : v.val r < 1 := by
    rw [hP]
    exact (P.valuation_lt_one_iff_mem (K := Φ) _).2 h1
  obtain ⟨f, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval k u).le hr
  have w085608 : f ≠ 0 := fun h0 => h2 (Subtype.ext (by simp [h0]))
  refine h3.ne ?_
  change v.val (Polynomial.aeval u f) = 1
  rw [(IsAlgClosed.splits f).eq_prod_roots, map_mul, map_mul, Polynomial.aeval_C,
    v.const _ (by simpa using w085608), one_mul, map_multiset_prod, map_multiset_prod]
  refine Multiset.prod_eq_one fun x hx => ?_
  simp only [Multiset.map_map, Multiset.mem_map] at hx
  obtain ⟨c, -, rfl⟩ := hx
  simpa using le_antisymm (v.w000389.1 (hu.v121055 (v.w133803 c))) (not_lt.1 (v.w263539.not.1 (h c)))

theorem w466619 {t : Φ} (ht : Transcendental k t) (u : Φ) :
    IsIntegral (Algebra.adjoin k {t}) u ↔ ∀ v : w877358 k Φ, v.w961495 t 0 → v.w961495 u 0 := by
  refine ⟨fun hu v w573381 => v.w311891 w573381 hu, fun h => ?_⟩
  obtain ⟨_, _, -⟩ := w071320 ht
  obtain ⟨b, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := integralClosure (Algebra.adjoin k {t}) Φ) Φ u fun P =>
      (w877358.w000389 (v404666 (w509576 t) P)).1 (h _ ((w877358.w000389 _).2
        (P.valuation_le_one (K := Φ) (algebraMap (Algebra.adjoin k {t}) _
          ⟨t, Algebra.self_mem_adjoin_singleton k t⟩))))
  exact b.2

theorem w877358.w340079 (v : w877358 k Φ) {t u : Φ} (ht : Transcendental k t) (w573381 : v.w961495 t 0) (hu : v.w961495 u 0) :
    ∃ b s : Φ, IsIntegral (Algebra.adjoin k {t}) b ∧ IsIntegral (Algebra.adjoin k {t}) s ∧ v.w961495 (s - 1) 1 ∧
      u * s = b := by
  obtain ⟨_, _, -⟩ := w071320 ht
  obtain ⟨P, hP⟩ := v.w255450 (w509576 t) fun b => v.w311891 w573381 b.2
  obtain ⟨b, s, e⟩ := P.exists_primeCompl_mul_eq_of_integer u
    ((w877358.w000389 (v404666 (w509576 t) P)).1 (hP ▸ hu))
  obtain ⟨c, hc⟩ := v.w280025 (v.w311891 w573381 s.1.2)
  have c0 : c ≠ 0 := fun h => s.2 ((P.valuation_lt_one_iff_mem (K := Φ) _).1 (by
    rw [h, map_zero, sub_zero, v.w263539, hP] at hc
    exact hc))
  have hi : IsIntegral (Algebra.adjoin k {t}) (algebraMap k Φ c⁻¹) :=
    isIntegral_algebraMap (x := algebraMap k (Algebra.adjoin k {t}) c⁻¹)
  refine ⟨_, _, hi.mul b.2, hi.mul s.1.2, ?_, (mul_left_comm _ _ _).trans (congrArg _ e)⟩
  simpa [mul_sub, c0] using (v.w133803 c⁻¹).mul hc

theorem w403828 {ι : Type} (y : ι → Φ) (x : ι → k) (hy : ∃ i, Transcendental k (y i))
    (h : ∀ A : MvPolynomial ι k, MvPolynomial.aeval y A = 0 → MvPolynomial.eval x A = 0) :
    ∃ v : w877358 k Φ, ∀ i, v.w961495 (y i - algebraMap k Φ (x i)) 1 := by
  let f : MvPolynomial ι k →+* Φ := (MvPolynomial.aeval y).toRingHom
  obtain ⟨O, h1, h2⟩ := ((RingHom.ker (MvPolynomial.eval x)).map
      f.rangeRestrict).image_subset_nonunits_valuationSubring fun h0 => by
    obtain ⟨A, w456038, w475049⟩ := (Ideal.mem_map_iff_of_surjective _ f.rangeRestrict_surjective).1
      ((Ideal.eq_top_iff_one _).1 h0)
    have w303567 : MvPolynomial.aeval y A = 1 := congrArg Subtype.val w475049
    simpa [RingHom.mem_ker.1 w456038] using h (A - 1) (by simp [w303567])
  have h3 : ∀ i, y i - algebraMap k Φ (x i) = 0 ∨ (y i - algebraMap k Φ (x i))⁻¹ ∉ O := fun i =>
    O.mem_nonunits_iff_or.1 (h2 ⟨_, Ideal.mem_map_of_mem _
      (x := MvPolynomial.X i - MvPolynomial.C (x i)) (by simp), (map_sub f _ _).trans (by simp [f])⟩)
  obtain ⟨v, w573381⟩ := w718779 O (fun c => h1 ⟨MvPolynomial.C c, by simp [f]⟩) fun h0 =>
    let ⟨i, hi⟩ := hy
    (h3 i).elim (sub_ne_zero.2 (v941678.1 hi _)) fun h => h (h0.ge trivial)
  refine ⟨v, fun i => v.w520643.2 ((h3 i).imp id fun h => ?_)⟩
  rw [w573381, v.w520643, not_or, v.w926864] at h
  omega

open scoped algebraAdjoinAdjoin in
theorem w861533 {t : Φ} (ht : Transcendental k t) :
    ∃ ω : Fin (v957260 k t) → Φ, (∀ j, IsIntegral (Algebra.adjoin k {t}) (ω j)) ∧
      LinearIndependent k fun p : ℕ × Fin (v957260 k t) => t ^ p.1 * ω p.2 := by
  have := w084198 ht
  obtain ⟨s, b, hb⟩ := FiniteDimensional.exists_is_basis_integral (Algebra.adjoin k {t}) k⟮t⟯ Φ
  let e : s ≃ Fin (v957260 k t) := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  have h1 : LinearIndependent k fun n : ℕ => AdjoinSimple.gen k t ^ n :=
    .of_comp k⟮t⟯.val.toLinearMap (by
      simpa [Function.comp_def] using (Polynomial.basisMonomials k).linearIndependent.map'
        (Polynomial.aeval t).toLinearMap (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 ht)))
  exact ⟨b ∘ e.symm, fun j => hb _,
    linearIndependent_smul h1 (b.linearIndependent.comp _ e.symm.injective)⟩

theorem w877358.v891008 (v : w877358 k Φ) (M : ℕ) : ∀ u, v.w961495 u 0 →
    ∃ a : Fin M → k, v.w961495 (u - ∑ j, a j • v.w405995 ^ (j : ℕ)) M := by
  induction M with
  | zero => exact fun u hu => ⟨0, by simpa using hu⟩
  | succ M ih =>
    intro u hu
    obtain ⟨c, hc⟩ := v.w280025 hu
    obtain ⟨a, ha⟩ := ih _ (by simpa using hc.mul (v.w271392 v.w405995⁻¹))
    refine ⟨Fin.cons c a, ?_⟩
    convert ha.mul (v.w271392 v.w405995) using 1
    · rw [sub_mul, inv_mul_cancel_right₀ v.w366030, Finset.sum_mul, Fin.sum_univ_succ, sub_sub]
      simp [Algebra.smul_def, pow_succ, mul_assoc]
    · simp

theorem w473078 {ι : Type} [Fintype ι] (m : ι → Φ) (S : Finset (w877358 k Φ)) (M : ℕ)
    (hm : ∀ v ∈ S, ∀ i, v.w961495 (m i) 0) (h : M * S.card < Fintype.card ι) :
    ∃ c : ι → k, c ≠ 0 ∧ ∀ v ∈ S, v.w961495 (∑ i, c i • m i) M := by
  choose a ha using fun (v : S) i => v.1.v891008 M (m i) (hm v v.2 i)
  obtain ⟨c, hc, i, hi⟩ := (Fintype.not_linearIndependent_iff (R := k)
    (v := fun i (p : Fin M × S) => a p.2 i p.1)).1 fun h' =>
      h.not_ge (by simpa using h'.fintype_card_le_finrank)
  refine ⟨c, fun h0 => hi (congrFun h0 i), fun v w573381 => ?_⟩
  have h1 : ∀ j, ∑ i, c i * a ⟨v, w573381⟩ i j = 0 := fun j => by simpa using congrFun hc (j, ⟨v, w573381⟩)
  convert w877358.w961495.v078602 (s := Finset.univ) fun i _ => (ha ⟨v, w573381⟩ i).smul (c i) using 1
  simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, h1]

end E291425
