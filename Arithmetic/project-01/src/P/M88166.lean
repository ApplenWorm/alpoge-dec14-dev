module
public import P.M06731

@[expose] public section

noncomputable section

namespace w439130.w611278.w193412

open IsDedekindDomain NumberField Polynomial

theorem w002915 {A : Type} [CommRing A] {S Y : Set A} {x : A}
    (hx : x ∈ Algebra.adjoin ℤ (S ∪ Y)) :
    ∃ T : Finset A, (T : Set A) ⊆ S ∧ x ∈ Algebra.adjoin ℤ ((T : Set A) ∪ Y) := by
  classical
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨{x}, by simpa using hx, Algebra.subset_adjoin (Or.inl (by simp))⟩
    · exact ⟨∅, by simp, Algebra.subset_adjoin (Or.inr hx)⟩
  | algebraMap r => exact ⟨∅, by simp, Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨T₁, h₁, hx⟩ := hx
    obtain ⟨T₂, h₂, hy⟩ := hy
    refine ⟨T₁ ∪ T₂, by simpa using And.intro h₁ h₂, Subalgebra.add_mem _ ?_ ?_⟩
    · exact Algebra.adjoin_mono (Set.union_subset_union_left _ (by simp)) hx
    · exact Algebra.adjoin_mono (Set.union_subset_union_left _ (by simp)) hy
  | mul x y _ _ hx hy =>
    obtain ⟨T₁, h₁, hx⟩ := hx
    obtain ⟨T₂, h₂, hy⟩ := hy
    refine ⟨T₁ ∪ T₂, by simpa using And.intro h₁ h₂, Subalgebra.mul_mem _ ?_ ?_⟩
    · exact Algebra.adjoin_mono (Set.union_subset_union_left _ (by simp)) hx
    · exact Algebra.adjoin_mono (Set.union_subset_union_left _ (by simp)) hy

theorem w364231 {A : Type} [CommRing A] {S Y : Set A} {z : A}
    (h : IsIntegral (Algebra.adjoin ℤ (S ∪ Y)) z) :
    ∃ T : Finset A, (T : Set A) ⊆ S ∧ IsIntegral (Algebra.adjoin ℤ ((T : Set A) ∪ Y)) z := by
  classical
  obtain ⟨p, w527694, hp⟩ := h
  choose T hTS hT using fun n => w002915 (p.coeff n).2
  refine ⟨p.support.biUnion T, ?_, ?_⟩
  · intro a ha
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe] at ha
    obtain ⟨n, -, ha⟩ := ha
    exact hTS n ha
  set R' := Algebra.adjoin ℤ (((p.support.biUnion T : Finset A) : Set A) ∪ Y)
  have hlift : p.map (algebraMap (Algebra.adjoin ℤ (S ∪ Y)) A) ∈
      Polynomial.lifts (algebraMap R' A) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    by_cases hn : n ∈ p.support
    · refine ⟨⟨(p.coeff n : A), ?_⟩, rfl⟩
      refine Algebra.adjoin_mono (Set.union_subset_union_left _ ?_) (hT n)
      intro a ha
      simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe]
      exact ⟨n, hn, ha⟩
    · rw [Polynomial.notMem_support_iff.mp hn, map_zero]
      exact ⟨0, map_zero _⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift
    (w527694.map _)
  refine ⟨q, hqm, ?_⟩
  rw [← Polynomial.eval_map, hq, Polynomial.eval_map]
  exact hp

theorem w161781 {K : Type} [Field K] {n : ℕ} (R₀ : Set K)
    (x : Fin (n + 1) → K) (hx : x 0 ≠ 0) (z : K)
    (h : IsIntegral (Algebra.adjoin ℤ (C '' R₀ ∪ Set.range (fun j => C (x j) * X))) (C z * X)) :
    IsIntegral (Algebra.adjoin ℤ (R₀ ∪ Set.range (fun j : Fin n => x j.succ / x 0))) (z / x 0) := by
  classical
  let φ : K[X] →ₐ[ℤ] K := (Polynomial.aeval (x 0)⁻¹).restrictScalars ℤ
  have hφ : ∀ p, φ p = Polynomial.eval (x 0)⁻¹ p := fun p => by
    simp [φ, Polynomial.coe_aeval_eq_eval]
  have hle : Algebra.adjoin ℤ (C '' R₀ ∪ Set.range (fun j => C (x j) * X)) ≤
      (Algebra.adjoin ℤ (R₀ ∪ Set.range (fun j : Fin n => x j.succ / x 0))).comap φ := by
    rw [Algebra.adjoin_le_iff]
    rintro q (⟨r, hr, rfl⟩ | ⟨j, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl (by simpa [hφ] using hr))
    · refine Fin.cases ?_ (fun i => ?_) j
      · simp only [SetLike.mem_coe, Subalgebra.mem_comap]
        rw [hφ]
        simp only [eval_mul, eval_C, eval_X, mul_inv_cancel₀ hx]
        exact Subalgebra.one_mem _
      · simp only [SetLike.mem_coe, Subalgebra.mem_comap]
        rw [hφ]
        exact Algebra.subset_adjoin (Or.inr ⟨i, by simp [div_eq_mul_inv]⟩)
  let ψ := (φ.comp (Algebra.adjoin ℤ (C '' R₀ ∪ Set.range (fun j => C (x j) * X))).val).codRestrict
    (Algebra.adjoin ℤ (R₀ ∪ Set.range (fun j : Fin n => x j.succ / x 0))) (fun a => hle a.2)
  have key := IsIntegral.map_of_comp_eq ψ.toRingHom φ.toRingHom (by ext a; rfl) h
  have hz : φ.toRingHom (C z * X) = z / x 0 := by
    show φ (C z * X) = _
    rw [hφ]; simp [div_eq_mul_inv]
  rwa [hz] at key

theorem w735601 {L K : Type} [Field L] [Field K]
    [Algebra L K] {n : ℕ} (x : Fin (n + 1) → K)
    (h : ∀ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) L), F.IsHomogeneous d →
      MvPolynomial.aeval x F = 0 → F = 0) :
    x 0 ≠ 0 ∧ AlgebraicIndependent L (fun j : Fin n => x j.succ / x 0) := by
  classical
  have hx0 : x 0 ≠ 0 := by
    intro h0
    exact MvPolynomial.X_ne_zero (R := L) (0 : Fin (n + 1))
      (h 1 (MvPolynomial.X 0) (MvPolynomial.isHomogeneous_X _ _) (by simp [h0]))
  refine ⟨hx0, ?_⟩
  rw [algebraicIndependent_iff]
  intro p hp
  set D := p.totalDegree with hD
  let φ : (Fin n →₀ ℕ) → (Fin (n + 1) →₀ ℕ) := fun m => Finsupp.cons (D - m.degree) m
  have w795580 : ∀ m ∈ p.support, m.degree ≤ D := by
    intro m hm
    have := MvPolynomial.le_totalDegree hm
    rwa [Finsupp.degree_apply]
  have w992415 : ∀ m ∈ p.support, (φ m).degree = D := by
    intro m hm
    have := w795580 m hm
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
    simp only [φ, Finsupp.cons_zero, Finsupp.cons_succ]
    rw [Finsupp.degree_eq_sum] at this ⊢
    omega
  let F : MvPolynomial (Fin (n + 1)) L :=
    ∑ m ∈ p.support, MvPolynomial.monomial (φ m) (p.coeff m)
  have hF : F.IsHomogeneous D := by
    apply MvPolynomial.IsHomogeneous.sum
    intro m hm
    exact MvPolynomial.isHomogeneous_monomial _ (w992415 m hm)
  have w644548 : MvPolynomial.aeval x F = x 0 ^ D * MvPolynomial.aeval (fun j => x j.succ / x 0) p := by
    conv_rhs => rw [p.as_sum]
    simp only [F, map_sum, Finset.mul_sum, MvPolynomial.aeval_monomial]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_succ]
    simp only [φ, Finsupp.cons_zero, Finsupp.cons_succ, div_pow, Finset.prod_div_distrib,
      Finset.prod_pow_eq_pow_sum]
    have hm' := w795580 m hm
    rw [Finsupp.degree_eq_sum] at hm'
    rw [Finsupp.degree_eq_sum]
    have w462571 : x 0 ^ D = x 0 ^ (D - ∑ i, m i) * x 0 ^ (∑ i, m i) := by
      rw [← pow_add, Nat.sub_add_cancel hm']
    rw [w462571]
    field_simp
  have hF0 := h D F hF (by rw [w644548, hp, mul_zero])
  ext m
  by_cases hm : m ∈ p.support
  · have hc := congrArg (fun q : MvPolynomial (Fin (n + 1)) L => q.coeff (φ m)) hF0
    simp only [F, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, AddMonoidAlgebra.coeff_zero] at hc
    rw [Finset.sum_eq_single m] at hc
    · simpa using hc
    · intro b _ hb
      split_ifs with w367314
      · exfalso
        apply hb
        have := congrArg (fun f : Fin (n + 1) →₀ ℕ => Finsupp.tail f) w367314
        simpa [φ, Finsupp.tail_cons] using this
      · rfl
    · intro h'; exact absurd hm h'
  · simpa using hm

theorem w793252 {L' M : Type} [Field L'] [NumberField L']
    [Field M] [Algebra L' M] (w' : HeightOneSpectrum (𝓞 L')) :
    ∃ V : ValuationSubring M, ∀ c : L', algebraMap L' M c ∈ V ↔ w'.valuation L' c ≤ 1 := by
  classical
  set O : ValuationSubring L' := (w'.valuation L').valuationSubring with hO
  obtain ⟨B, hle, hloc⟩ :=
    (O.toLocalSubring.map (algebraMap L' M)).exists_le_valuationSubring
  refine ⟨B, fun c => ⟨fun hc => ?_, fun hc => hle ⟨c, hc, rfl⟩⟩⟩
  by_contra w573381
  have hc0 : c ≠ 0 := by rintro rfl; simp at w573381
  have hinv : c⁻¹ ∈ O := by
    rw [hO, Valuation.mem_valuationSubring_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp w573381))
  have hmem : algebraMap L' M c⁻¹ ∈ (O.toLocalSubring.map (algebraMap L' M)).toSubring :=
    ⟨c⁻¹, hinv, rfl⟩
  set x : (O.toLocalSubring.map (algebraMap L' M)).toSubring := ⟨_, hmem⟩
  have hunit : IsUnit (Subring.inclusion hle x) :=
    IsUnit.of_mul_eq_one (b := (⟨algebraMap L' M c, hc⟩ : B))
      (Subtype.ext (by
        change algebraMap L' M c⁻¹ * algebraMap L' M c = 1
        rw [← map_mul, inv_mul_cancel₀ hc0, map_one]))
  obtain ⟨y, hy⟩ := (hloc.map_nonunit x hunit).exists_right_inv
  obtain ⟨c', hc', w924030⟩ := y.2
  have w107972 : algebraMap L' M c⁻¹ * algebraMap L' M c' = 1 := by
    rw [w924030]; exact congrArg Subtype.val hy
  have hcc : c' = c := by
    rw [← map_mul, ← map_one (algebraMap L' M)] at w107972
    have := (algebraMap L' M).injective w107972
    field_simp at this
    exact this
  apply w573381
  rw [← Valuation.mem_valuationSubring_iff, ← hcc]
  exact hc'

theorem w883315 {M : Type} [Field M] [IsAlgClosed M]
    (V : ValuationSubring M) : Infinite (IsLocalRing.ResidueField V) := by
  classical
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have := Fintype.ofFinite (IsLocalRing.ResidueField V)
  set q := Fintype.card (IsLocalRing.ResidueField V) with hq
  have w094685 : 1 < q := Fintype.one_lt_card
  have w795580 : ∀ (R : Type) [CommRing R] [Nontrivial R],
      ((X : R[X]) + 1).degree < ((X : R[X]) ^ q).degree := by
    intro R _ _
    rw [degree_X_pow, ← C_1, degree_X_add_C]
    exact_mod_cast w094685
  have hmonic : ((X : V[X]) ^ q - (X + 1)).Monic :=
    (monic_X_pow q).sub_of_left (w795580 V)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root ((X : M[X]) ^ q - (X + 1)) (by
    rw [degree_sub_eq_left_of_degree_lt (w795580 M), degree_X_pow]
    exact_mod_cast (by omega : q ≠ 0))
  have hz' : z ^ q - (z + 1) = 0 := by simpa using hz
  have hint : IsIntegral V z :=
    ⟨(X : V[X]) ^ q - (X + 1), hmonic, by simpa [eval₂_sub, eval₂_add] using hz'⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hy : y ^ q - (y + 1) = 0 := by
    apply Subtype.ext
    simpa using hz'
  have hres := congrArg (IsLocalRing.residue V) hy
  rw [map_sub, map_add, map_pow, map_one, map_zero, FiniteField.pow_card] at hres
  simp at hres

theorem w947765 {E M : Type} [Field E] [NumberField E] [Field M]
    (f : E →+* M) (V : ValuationSubring M) (hV : ∃ e : E, f e ∉ V) :
    ∃ w : HeightOneSpectrum (𝓞 E), ∀ e : E, w.valuation E e ≤ 1 ↔ f e ∈ V := by
  set V' : ValuationSubring E := V.comap f with w838645
  have hmem : ∀ e : E, e ∈ V' ↔ f e ∈ V := fun e => ValuationSubring.mem_comap
  have hint : ∀ r : 𝓞 E, (algebraMap (𝓞 E) E r) ∈ V' := by
    intro r
    have h1 : IsIntegral ℤ (algebraMap (𝓞 E) E r) := r.isIntegral_coe
    have h2 : IsIntegral V' (algebraMap (𝓞 E) E r) := h1.tower_top
    obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V') (K := E)).mp h2
    rw [← hy]
    exact y.2
  let φ : 𝓞 E →+* V' := (algebraMap (𝓞 E) E).codRestrict V'.toSubring hint
  have hφ : ∀ r : 𝓞 E, ((φ r : V') : E) = algebraMap (𝓞 E) E r := fun r => rfl
  let P : Ideal (𝓞 E) := (IsLocalRing.maximalIdeal V').comap φ
  have hPprime : P.IsPrime := Ideal.comap_isPrime _ _
  have w538174 : ∀ r : 𝓞 E, r ∉ P → (algebraMap (𝓞 E) E r)⁻¹ ∈ V' := by
    intro r hr
    have hu : IsUnit (φ r) := by
      by_contra h
      exact hr ((IsLocalRing.mem_maximalIdeal _).mpr h)
    obtain ⟨u, hu⟩ := hu
    have : ((u⁻¹ : V'ˣ) : V') * φ r = 1 := by rw [← hu]; exact u.inv_mul
    have h3 : ((((u⁻¹ : V'ˣ) : V') : E)) * algebraMap (𝓞 E) E r = 1 := by
      rw [← hφ]; exact_mod_cast congrArg (fun t : V' => (t : E)) this
    rw [← eq_inv_of_mul_eq_one_left h3]
    exact ((u⁻¹ : V'ˣ) : V').2
  have w886670 : ∀ r : 𝓞 E, (algebraMap (𝓞 E) E r)⁻¹ ∈ V' → algebraMap (𝓞 E) E r ≠ 0 → r ∉ P := by
    intro r hinv w713276 hr
    have hr' : φ r ∈ IsLocalRing.maximalIdeal V' := hr
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hr'
    apply hr'
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
    show algebraMap (𝓞 E) E r * (algebraMap (𝓞 E) E r)⁻¹ = 1
    exact mul_inv_cancel₀ w713276
  have w407867 : P ≠ ⊥ := by
    intro hbot
    obtain ⟨e, he⟩ := hV
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) e
    apply he
    rw [← hmem, div_eq_mul_inv]
    refine V'.mul_mem _ _ (hint a) (w538174 b ?_)
    rw [hbot, Ideal.mem_bot]
    exact nonZeroDivisors.ne_zero hb
  let w : HeightOneSpectrum (𝓞 E) := ⟨P, hPprime, w407867⟩
  have w573277 : ∀ r : 𝓞 E, r ∉ P → w.valuation E (algebraMap (𝓞 E) E r) = 1 := by
    intro r hr
    refine le_antisymm (w.valuation_le_one r) (not_lt.mp fun h => hr ?_)
    exact (w.valuation_lt_one_iff_mem r).mp h
  refine ⟨w, fun e => ?_⟩
  rw [← hmem]
  obtain ⟨n, d, h | h⟩ := w.exists_primeCompl_mul_eq_or_mul_eq (K := E) e
  · have hd : (d : 𝓞 E) ∉ P := d.2
    have w579870 : algebraMap (𝓞 E) E d ≠ 0 := by
      intro h0
      have := w573277 _ hd
      rw [h0, map_zero] at this
      exact zero_ne_one this
    have he : e = algebraMap (𝓞 E) E n * (algebraMap (𝓞 E) E d)⁻¹ := by
      rw [← h, mul_assoc, mul_inv_cancel₀ w579870, mul_one]
    constructor
    · intro _
      rw [he]
      exact V'.mul_mem _ _ (hint n) (w538174 _ hd)
    · intro _
      rw [he, map_mul, map_inv₀, w573277 _ hd, inv_one, mul_one]
      exact w.valuation_le_one n
  · have hd : (d : 𝓞 E) ∉ P := d.2
    have w579870 : algebraMap (𝓞 E) E d ≠ 0 := by
      intro h0
      have := w573277 _ hd
      rw [h0, map_zero] at this
      exact zero_ne_one this
    have w143865 : algebraMap (𝓞 E) E n ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h
      exact w579870 h.symm
    have he0 : e ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at h
      exact w579870 h.symm
    have he : e = algebraMap (𝓞 E) E d * (algebraMap (𝓞 E) E n)⁻¹ := by
      rw [← h, mul_assoc, mul_inv_cancel₀ w143865, mul_one]
    by_cases hn : (n : 𝓞 E) ∈ P
    · have hlt : w.valuation E (algebraMap (𝓞 E) E n) < 1 := (w.valuation_lt_one_iff_mem n).mpr hn
      constructor
      · intro hle
        exfalso
        have h1 : w.valuation E e * w.valuation E (algebraMap (𝓞 E) E n) = 1 := by
          rw [← map_mul, h, w573277 _ hd]
        have h2 : w.valuation E e * w.valuation E (algebraMap (𝓞 E) E n) < 1 :=
          lt_of_le_of_lt (mul_le_of_le_one_left' hle) hlt
        exact (ne_of_lt h2) h1
      · intro w654133
        exfalso
        have hinv : (algebraMap (𝓞 E) E n)⁻¹ = e * (algebraMap (𝓞 E) E d)⁻¹ := by
          rw [← h]; field_simp
        exact w886670 n (hinv ▸ V'.mul_mem _ _ w654133 (w538174 d hd)) w143865 hn
    · constructor
      · intro _
        rw [he]
        exact V'.mul_mem _ _ (hint d) (w538174 _ hn)
      · intro _
        rw [he, map_mul, map_inv₀, w573277 _ hd, w573277 _ hn, inv_one, mul_one]

theorem w721507 {L' K' Ω : Type} [Field L'] [Field K'] [Field Ω]
    [Algebra L' K'] [Algebra K' Ω] [Algebra L' Ω] [IsScalarTower L' K' Ω]
    [Algebra.IsAlgebraic K' Ω] {n : ℕ} {x : Fin n → K'} (hx : IsTranscendenceBasis L' x) :
    Algebra.trdeg (algebraicClosure L' Ω) Ω = n := by
  have h1 : IsTranscendenceBasis L' (algebraMap K' Ω ∘ x) := hx.algebraMap_comp
  have h2 : Cardinal.mk (Fin n) = Algebra.trdeg L' Ω := h1.cardinalMk_eq_trdeg
  have h3 := trdeg_add_eq L' (algebraicClosure L' Ω) (A := Ω)
  rw [trdeg_eq_zero (R := L') (A := algebraicClosure L' Ω), zero_add, ← h2,
    Cardinal.mk_fin] at h3
  exact h3

theorem w382922 {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω] {ι : Type}
    [Fintype ι] (z : ι → Ω) {m : ℕ} (u : Fin m → Ω) (hu : AlgebraicIndependent M u)
    (R₀ : Set Ω) (hR₀ : R₀ ⊆ Set.range (algebraMap M Ω))
    (hz : ∀ c, IsIntegral (Algebra.adjoin ℤ (R₀ ∪ Set.range u)) (z c))
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin M (Set.range z)) Ω) :
    Algebra.trdeg M Ω = m := by
  set F := IntermediateField.adjoin M (Set.range u)
  have hle : ∀ r ∈ Algebra.adjoin ℤ (R₀ ∪ Set.range u), r ∈ F := by
    intro r hr
    have : Algebra.adjoin ℤ (R₀ ∪ Set.range u) ≤ F.toSubalgebra.restrictScalars ℤ := by
      rw [Algebra.adjoin_le_iff]
      rintro y (hy | ⟨j, rfl⟩)
      · obtain ⟨e, rfl⟩ := hR₀ hy
        exact F.algebraMap_mem e
      · exact IntermediateField.subset_adjoin M _ ⟨j, rfl⟩
    exact this hr
  have w191572 : ∀ c, IsIntegral F (z c) := by
    intro c
    let φ : Algebra.adjoin ℤ (R₀ ∪ Set.range u) →+* F :=
      (Algebra.adjoin ℤ (R₀ ∪ Set.range u)).val.toRingHom.codRestrict F (fun r => hle r r.2)
    exact IsIntegral.map_of_comp_eq φ (RingHom.id Ω) (by ext; rfl) (hz c)
  set E := IntermediateField.adjoin F (Set.range z)
  have hFE : Algebra.IsAlgebraic F E := by
    rw [IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic]
    rintro _ ⟨c, rfl⟩
    exact (w191572 c).isAlgebraic
  have w146147 : Algebra.IsAlgebraic E Ω := by
    have w400025 : ∀ y ∈ IntermediateField.adjoin M (Set.range z), y ∈ E := by
      intro y hy
      have : IntermediateField.adjoin M (Set.range z) ≤ E.restrictScalars M := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨c, rfl⟩
        exact IntermediateField.subset_adjoin F _ ⟨c, rfl⟩
      exact this hy
    constructor
    intro w
    let ψ : IntermediateField.adjoin M (Set.range z) →+* E :=
      (IntermediateField.adjoin M (Set.range z)).val.toRingHom.codRestrict E
        (fun r => w400025 r r.2)
    exact (IsIntegral.map_of_comp_eq ψ (RingHom.id Ω) (by ext; rfl)
      (halg.isAlgebraic w).isIntegral).isAlgebraic
  have w054332 : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.trans F E Ω
  have hA : Algebra.IsAlgebraic (Algebra.adjoin M (Set.range u)) Ω :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp w054332
  have hb : IsTranscendenceBasis M u := hu.isTranscendenceBasis_iff_isAlgebraic.mpr hA
  have := hb.cardinalMk_eq_trdeg
  rw [Cardinal.mk_fin] at this
  exact this.symm

theorem w706557 {K : Type} [Field K] (R₀ : Set K) :
    ¬ IsIntegral (Algebra.adjoin ℤ (C '' R₀)) (X : K[X]) := by
  intro h
  have hC : ∀ y ∈ Algebra.adjoin ℤ (C '' R₀), y ∈ Set.range (C : K → K[X]) := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy => obtain ⟨k, -, rfl⟩ := hy; exact ⟨k, rfl⟩
    | algebraMap r => exact ⟨(r : K), by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, rfl⟩ := hy
      obtain ⟨b, rfl⟩ := hz
      exact ⟨a + b, C_add⟩
    | mul y z _ _ hy hz =>
      obtain ⟨a, rfl⟩ := hy
      obtain ⟨b, rfl⟩ := hz
      exact ⟨a * b, C_mul⟩
  obtain ⟨p, w527694, hp⟩ := h
  have hlift : p.map (algebraMap (Algebra.adjoin ℤ (C '' R₀)) K[X]) ∈
      Polynomial.lifts (C : K →+* K[X]) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact hC _ (p.coeff n).2
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (w527694.map _)
  apply Polynomial.transcendental_X K
  refine ⟨q, hqm.ne_zero, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.algebraMap_eq, ← Polynomial.eval_map, hq,
    Polynomial.eval_map]
  exact hp

theorem w241753 {A B : Type} [CommRing A] [CommRing B]
    (g : A →+* B) (hg : Function.Injective g) (S : Set A) (T : Set B) (hT : T ⊆ g '' S) (z : A)
    (h : IsIntegral (Algebra.adjoin ℤ T) (g z)) : IsIntegral (Algebra.adjoin ℤ S) z := by
  obtain ⟨p, w527694, hp⟩ := h
  have hT' : ∀ y ∈ Algebra.adjoin ℤ T, ∃ x ∈ Algebra.adjoin ℤ S, g x = y := by
    intro y hy
    have : y ∈ (Algebra.adjoin ℤ S).map g.toIntAlgHom := by
      rw [AlgHom.map_adjoin]
      exact Algebra.adjoin_mono hT hy
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 this
    exact ⟨x, hx, rfl⟩
  have hlift : p.map (algebraMap (Algebra.adjoin ℤ T) B) ∈
      Polynomial.lifts (g.comp (algebraMap (Algebra.adjoin ℤ S) A)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    obtain ⟨x, hx, hgx⟩ := hT' _ (p.coeff n).2
    exact ⟨⟨x, hx⟩, hgx⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (w527694.map _)
  refine ⟨q, hqm, hg ?_⟩
  rw [Polynomial.hom_eval₂, map_zero, ← Polynomial.eval_map, hq, Polynomial.eval_map]
  exact hp

theorem w702068 {L' K' M Ω : Type} [Field L'] [Field K'] [Field M]
    [Field Ω] [Algebra L' K'] [Algebra K' Ω] [Algebra L' Ω] [IsScalarTower L' K' Ω]
    [Algebra L' M] [Algebra M Ω] [IsScalarTower L' M Ω] [Algebra.IsAlgebraic K' Ω] {ι : Type}
    (r : ι → K') (hgen : IntermediateField.adjoin L' (Set.range r) = ⊤)
    (F : IntermediateField M Ω) (hr : ∀ c, algebraMap K' Ω (r c) ∈ F) :
    Algebra.IsAlgebraic F Ω := by
  have h : ∀ y : K', algebraMap K' Ω y ∈ F := by
    intro y
    let φ : K' →ₐ[L'] Ω := IsScalarTower.toAlgHom L' K' Ω
    have hy : y ∈ IntermediateField.adjoin L' (Set.range r) := hgen ▸ IntermediateField.mem_top
    have h1 : φ y ∈ (IntermediateField.adjoin L' (Set.range r)).map φ :=
      (IntermediateField.mem_map _).2 ⟨y, hy, rfl⟩
    rw [IntermediateField.adjoin_map] at h1
    have h2 : IntermediateField.adjoin L' (φ '' Set.range r) ≤ F.restrictScalars L' := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
      exact hr c
    exact h2 h1
  let : Algebra K' F := ((algebraMap K' Ω).codRestrict F h).toAlgebra
  have : IsScalarTower K' F Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact Algebra.IsAlgebraic.tower_top (K := K') F

theorem w468956 {K Γ : Type} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {x : K} (hx : x ≠ 0) :
    v x < 1 ↔ ¬ v x⁻¹ ≤ 1 := by
  rw [not_le, Valuation.one_lt_val_iff v (inv_ne_zero hx), inv_inv]

end w439130.w611278.w193412
