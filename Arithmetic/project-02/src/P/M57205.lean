import P.M83199
import P.M82064

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace w439130.w705092.w151119.w512191
open w541206 IsDedekindDomain HeightOneSpectrum


theorem w761177 {K : Type} [Field K] [NumberField K] (v : FinitePlace K) (t : K) :
    t ∈ valuationSubringAtPrime K v.maximalIdeal ↔ v t ≤ 1 := by
  rw [valuationSubringAtPrime_eq_valuationSubring, Valuation.mem_valuationSubring_iff,
    ← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]
  rw [adicAbv_def]
  simp only [NNReal.coe_le_one]
  exact (WithZeroMulInt.toNNReal_le_one_iff (one_lt_absNorm_nnreal _)).symm

theorem v176407 {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    (t : valuationSubringAtPrime K v.maximalIdeal) : IsUnit t ↔ v (t : K) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 := (w761177 v _).1 u.1.2
    have h2 := (w761177 v _).1 u.2.2
    have h3 : v ((u.1 : K)) * v ((u.2 : K)) = 1 := by
      rw [← map_mul]
      have : ((u.1 : K)) * (u.2 : K) = 1 := by
        exact_mod_cast congrArg (fun s : valuationSubringAtPrime K v.maximalIdeal => (s : K)) u.val_inv
      rw [this, map_one]
    have h0 : 0 ≤ v ((u.1 : K)) := by positivity
    have w918091 : 0 ≤ v ((u.2 : K)) := by positivity
    nlinarith
  · intro h
    have ht : (t : K) ≠ 0 := by
      intro h0; rw [h0, map_zero] at h; exact zero_ne_one h
    have hinv : (t : K)⁻¹ ∈ valuationSubringAtPrime K v.maximalIdeal := by
      rw [w761177, map_inv₀, h, inv_one]
    refine ⟨⟨t, ⟨_, hinv⟩, ?_, ?_⟩, rfl⟩ <;> ext <;> simp [ht]

theorem v047981 {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    (t : valuationSubringAtPrime K v.maximalIdeal) :
    t ∈ IsLocalRing.maximalIdeal (valuationSubringAtPrime K v.maximalIdeal) ↔ v (t : K) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, v176407]
  have := (w761177 v _).1 t.2
  constructor
  · intro h; exact lt_of_le_of_ne this h
  · intro h h'; exact (ne_of_lt h) h'

theorem w728574 {K : Type} [Field K] [NumberField K] (v : FinitePlace K) :
    IsDiscreteValuationRing (valuationSubringAtPrime K v.maximalIdeal) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) v.maximalIdeal.ne_bot _

theorem w021558 {K : Type} [Field K] [NumberField K] (v : FinitePlace K) :
    Finite (IsLocalRing.ResidueField (valuationSubringAtPrime K v.maximalIdeal)) :=
  Finite.of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal v.maximalIdeal.asIdeal
    (valuationSubringAtPrime K v.maximalIdeal)).toEquiv

theorem w954918 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : w042895 R) (h : w300133 G) :
    w300133 (map f G) := by
  intro L _ _ x y i hx hy h0 hg hh
  let _ : Algebra R L := ((algebraMap S L).comp f).toAlgebra
  have key : ∀ p : w042895 R, aeval x (map f p) = aeval x p := by
    intro p
    rw [aeval_def, aeval_def, eval₂_map]
    rfl
  refine h L x y i hx hy ?_ ?_ ?_
  · rwa [← key]
  · funext j
    have := congrFun hg j
    simp only [w466165, Pi.zero_apply] at this ⊢
    rwa [pderiv_map, key] at this
  · intro j hj
    have := hh j hj
    simpa only [pderiv_map, key] using this

theorem w239996 {K : Type} [Field K] (S : Subring K) {f g : K⸨X⸩} (hf : v804745 (S : Set K) f)
    (hg : v804745 (S : Set K) g) : v804745 (S : Set K) (f * g) := by
  intro n
  rw [HahnSeries.coeff_mul]
  exact S.sum_mem fun w842588 _ => S.mul_mem (hf _) (hg _)

theorem w686438 {K : Type} [Field K] (S : Subring K) {f g : K⸨X⸩} (hf : v804745 (S : Set K) f)
    (hg : v804745 (S : Set K) g) : v804745 (S : Set K) (f + g) := by
  intro n
  rw [HahnSeries.coeff_add]
  exact S.add_mem (hf _) (hg _)

theorem w308378 {K : Type} [Field K] (S : Subring K) {μ : K} (hμ : μ ∈ S) :
    v804745 (S : Set K) (HahnSeries.C μ : K⸨X⸩) := by
  intro n
  rw [HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs
  · exact hμ
  · exact S.zero_mem

theorem w331372 {K : Type} [Field K] (S : Subring K)
    (hS : ∀ r : K, r ∉ S → r⁻¹ ∈ S) {y z : K⸨X⸩} (hy : v804745 (S : Set K) y)
    (hz : v804745 (S : Set K) z) (f : K⸨X⸩) (hf : f ∈ Algebra.adjoin K {y, z}) :
    ∃ μ ∈ S, μ ≠ 0 ∧ v804745 (S : Set K) (HahnSeries.C μ * f) := by
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    refine ⟨1, S.one_mem, one_ne_zero, ?_⟩
    rw [map_one, one_mul]
    rcases hg with rfl | rfl
    · exact hy
    · exact hz
  | algebraMap r =>
    rw [show algebraMap K K⸨X⸩ r = HahnSeries.C r from LaurentSeries.algebraMap_apply _ _]
    by_cases hr : r ∈ S
    · exact ⟨1, S.one_mem, one_ne_zero, by rw [map_one, one_mul]; exact w308378 S hr⟩
    · have hr0 : r ≠ 0 := fun h => hr (h ▸ S.zero_mem)
      refine ⟨r⁻¹, hS r hr, inv_ne_zero hr0, ?_⟩
      rw [← map_mul, inv_mul_cancel₀ hr0]
      exact w308378 S S.one_mem
  | add f g _ _ hf hg =>
    obtain ⟨μ, hμ, hμ0, hfμ⟩ := hf
    obtain ⟨ν, hν, w221587, hgν⟩ := hg
    refine ⟨μ * ν, S.mul_mem hμ hν, mul_ne_zero hμ0 w221587, ?_⟩
    have : HahnSeries.C (μ * ν) * (f + g) =
        HahnSeries.C ν * (HahnSeries.C μ * f) + HahnSeries.C μ * (HahnSeries.C ν * g) := by
      rw [map_mul]; ring
    rw [this]
    exact w686438 S (w239996 S (w308378 S hν) hfμ) (w239996 S (w308378 S hμ) hgν)
  | mul f g _ _ hf hg =>
    obtain ⟨μ, hμ, hμ0, hfμ⟩ := hf
    obtain ⟨ν, hν, w221587, hgν⟩ := hg
    refine ⟨μ * ν, S.mul_mem hμ hν, mul_ne_zero hμ0 w221587, ?_⟩
    have : HahnSeries.C (μ * ν) * (f * g) = (HahnSeries.C μ * f) * (HahnSeries.C ν * g) := by
      rw [map_mul]; ring
    rw [this]
    exact w239996 S hfμ hgν

theorem w313749 {K : Type} [Field K] {G : w042895 K} {x : Fin 3 → K} {X : Fin 3 → K⸨X⸩} {ρ : K⸨X⸩}
    (h : w863326 G x X ρ) {b : K} (hb : b ≠ 0) :
    w863326 (C b * G) x X (HahnSeries.C b⁻¹ * ρ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hc : ∀ n, (HahnSeries.C b⁻¹ * ρ).coeff n = b⁻¹ * ρ.coeff n := by
    intro n; rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  refine ⟨?_, h2, ?_, ?_, ?_⟩
  · rw [map_mul, h1, mul_zero]
  · intro n hn; rw [hc, h3 n hn, mul_zero]
  · rw [hc]; exact (isUnit_iff_ne_zero.2 (inv_ne_zero hb)).mul h4
  · rw [h5]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, w466165, pderiv_C_mul, map_mul, aeval_C]
    rw [show algebraMap K K⸨X⸩ b = HahnSeries.C b from LaurentSeries.algebraMap_apply _ _]
    rw [mul_comm (HahnSeries.C b⁻¹) ρ, mul_assoc ρ, ← mul_assoc (HahnSeries.C b⁻¹), ← map_mul,
      inv_mul_cancel₀ hb, map_one, one_mul]

theorem w319597 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ)
    (G : w042895 R) : φ (v080867 Δ G) = v080867 Δ (map φ G) := by
  simp only [v080867, coeff_map]
  exact MvPolynomial.comp_aeval_apply _ φ.toIntAlgHom Δ

theorem w370444 {K L' : Type} [Field K] [Field L'] (φ : K →+* L') {G : w042895 K}
    (hs : w209013 G) {a : K} (ha : a ≠ 0) : w209013 (map φ (C a * G)) := by
  intro L _ ρ x h1 h2
  have hρ : ρ (φ a) ≠ 0 := by simp [ha]
  apply hs L (ρ.comp φ) x
  · rw [eval₂_map, eval₂_mul, eval₂_C] at h1
    exact (mul_eq_zero.1 h1).resolve_left hρ
  · intro i
    have := h2 i
    rw [pderiv_map, eval₂_map, pderiv_C_mul, eval₂_mul, eval₂_C] at this
    exact (mul_eq_zero.1 this).resolve_left hρ

theorem w734893 {K : Type} [Field K] {S T : Set K} {f : K⸨X⸩} (hf : v804745 S f) (h : S ⊆ T) : v804745 T f :=
  fun n => h (hf n)

theorem w603808 {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ) (hΔ : w900539 δ Δ)
    (w623581 : v746865.w920195) (fs : w868406) (w533946 : w984841)
    {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (v : FinitePlace E) (w573381 : v ∈ v746865.v834982 E {w})
    (G : w042895 F) (hG : G.IsHomogeneous δ) (hs : w209013 G) (a : F) (ha : ∀ m, w (a * G.coeff m) ≤ 1)
    (x : Fin 3 → E) (hx : x ≠ 0) (X' : Fin 3 → E⸨X⸩) (ρ' c y z : E⸨X⸩)
    (hb : w863326 (map (algebraMap F E) G) x X' ρ') (hc : c ≠ 0)
    (w562137 : ∀ j, c * X' j ∈ Algebra.adjoin E {y, z}) (hy : v804745 {t | v t ≤ 1} y)
    (hz : v804745 {t | v t ≤ 1} z) :
    ((⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v (algebraMap F E a)) ^ 2 *
        v (algebraMap F E (v080867 Δ (C a * G))) ≤ 1 ∧
      ((∀ s t : F, w s < 1 → w t < 1 → v080867 Δ (C a * G) ≠ s * t) →
        (⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v (algebraMap F E a) ≤ 1) := by
  classical
  by_cases ha0 : a = 0
  · subst ha0
    simp
  have := w728574 v
  have := w728574 w
  have := w021558 w
  set w309906 := valuationSubringAtPrime F w.maximalIdeal
  set w878349 := valuationSubringAtPrime E v.maximalIdeal
  have hle : ∀ t : F, v (algebraMap F E t) ≤ 1 ↔ w t ≤ 1 := fun t => ((w623581.2.2.1 F E).2.2 w v w573381 t).1
  have heq1 : ∀ t : F, v (algebraMap F E t) = 1 ↔ w t = 1 := fun t => ((w623581.2.2.1 F E).2.2 w v w573381 t).2
  let ι : w309906 →+* w878349 := ((algebraMap F E).comp w309906.subtype).codRestrict w878349
    (fun t => (w761177 v _).2 ((hle t).2 ((w761177 w _).1 t.2)))
  have hι : ∀ t : w309906, ((ι t : w878349) : E) = algebraMap F E t := fun t => rfl
  have : IsLocalHom ι := ⟨fun t ht => by
    rw [v176407 v, hι] at ht
    rw [v176407 w]
    exact (heq1 _).1 ht⟩
  have w639332 : ∀ m, (C a * G).coeff m ∈ w309906 := fun m => by
    rw [coeff_C_mul, w761177]; exact ha m
  let w486039 : w042895 w309906 := ∑ m ∈ (C a * G).support, monomial m (⟨(C a * G).coeff m, w639332 m⟩ : w309906)
  have w509544 : ∀ m, ((w486039.coeff m : w309906) : F) = (C a * G).coeff m := fun m => by
    simp only [w486039, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [MvPolynomial.notMem_support_iff] at h
      simp [h]
  have w089497 : map (algebraMap w309906 F) w486039 = C a * G := by
    ext m; rw [coeff_map]; exact w509544 m
  have w868705 : (C a * G).IsHomogeneous δ := by simpa using (isHomogeneous_C (Fin 3) a).mul hG
  have w342921 : w486039.IsHomogeneous δ := by
    intro m hm
    exact w868705 (fun h0 => hm (Subtype.ext (by rw [w509544, h0]; rfl)))
  have w117100 : map (algebraMap w878349 E) (map ι w486039) = map (algebraMap F E) (C a * G) := by
    rw [map_map, ← w089497, map_map]; rfl
  have w107972 : algebraMap w878349 E (v080867 Δ (map ι w486039)) = algebraMap F E (v080867 Δ (C a * G)) := by
    rw [w319597, w117100, ← w319597]
  have w036893 : w209013 (map (algebraMap F E) (C a * G)) := w370444 _ hs ha0
  have w185222 : (map (algebraMap F E) (C a * G)).IsHomogeneous δ := w868705.map _
  have w713276 : v080867 Δ (map ι w486039) ≠ 0 := by
    intro h0
    have h1 := w107972
    rw [h0, map_zero, w319597] at h1
    exact w719750.w658568 (by omega) hΔ _ w185222 w036893 h1.symm
  have w931121 : algebraMap F E a ≠ 0 := (map_ne_zero _).2 ha0
  have w751357 : w863326 (map (algebraMap w878349 E) (map ι w486039)) x X'
      (HahnSeries.C (algebraMap F E a)⁻¹ * ρ') := by
    rw [w117100, map_mul, map_C]; exact w313749 hb w931121
  have w729437 : ∀ r : E, r ∉ w878349.toSubring → r⁻¹ ∈ w878349.toSubring :=
    fun r hr => (w878349.mem_or_inv_mem r).resolve_left hr
  have hsub : {t : E | v t ≤ 1} ⊆ (w878349.toSubring : Set E) := fun t ht => (w761177 v t).2 ht
  choose μ hμ hμ0 w296000 using fun j => w331372 w878349.toSubring w729437 (w734893 hy hsub)
    (w734893 hz hsub) _ (w562137 j)
  have hrange : (w878349.toSubring : Set E) ⊆ ((algebraMap w878349 E).range : Set E) := fun t ht => ⟨⟨t, ht⟩, rfl⟩
  have hW : ∀ j, v804745 ((algebraMap w878349 E).range : Set E) (HahnSeries.C (∏ k, μ k) * c * X' j) := by
    intro j
    refine w734893 ?_ hrange
    have : HahnSeries.C (∏ k, μ k) * c * X' j =
        HahnSeries.C (∏ k ∈ Finset.univ.erase j, μ k) * (HahnSeries.C (μ j) * (c * X' j)) := by
      rw [← Finset.prod_erase_mul Finset.univ μ (Finset.mem_univ j), map_mul]; ring
    rw [this]
    exact w239996 _ (w308378 _ (w878349.toSubring.prod_mem fun k _ => hμ k)) (w296000 j)
  have w120835 : HahnSeries.C (∏ k, μ k) * c ≠ 0 :=
    mul_ne_zero (by simp [Finset.prod_ne_zero_iff, hμ0]) hc
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun j => v (x j))
  have key := fs δ Δ hδ hΔ w878349 E (map ι w486039) x X' (HahnSeries.C (algebraMap F E a)⁻¹ * ρ')
    (HahnSeries.C (∏ k, μ k) * c) i (w342921.map ι) w713276 hx w751357 w120835 hW
  have hR : ∀ t, t ∈ (algebraMap w878349 E).range → v t ≤ 1 := by
    rintro t ⟨s, rfl⟩; exact (w761177 v _).1 s.2
  have w149737 : (HahnSeries.C (algebraMap F E a)⁻¹ * ρ').coeff 0 = (algebraMap F E a)⁻¹ * ρ'.coeff 0 := by
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  have w365541 : v (x i ^ (δ - 3) * (HahnSeries.C (algebraMap F E a)⁻¹ * ρ').coeff 0) =
      (⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v (algebraMap F E a) := by
    rw [w149737, map_mul, map_pow, map_mul, map_inv₀, ← hi]; ring
  refine ⟨?_, fun w585416 => ?_⟩
  · have h1 := hR _ key.1
    rwa [w107972, map_mul, map_pow, w365541] at h1
  · have w654061 : v080867 Δ w486039 ∉ IsLocalRing.maximalIdeal w309906 ^ 2 := by
      intro hm
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible w309906
      have w169334 : ϖ ∈ IsLocalRing.maximalIdeal w309906 := hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ
      rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hm
      obtain ⟨u, hu⟩ := hm
      have w264422 : ϖ * u ∈ IsLocalRing.maximalIdeal w309906 := Ideal.mul_mem_right _ _ w169334
      apply w585416 (ϖ : F) ((ϖ * u : w309906) : F) ((v047981 w _).1 w169334)
        ((v047981 w _).1 w264422)
      have h2 : algebraMap w309906 F (v080867 Δ w486039) = v080867 Δ (C a * G) := by rw [w319597, w089497]
      rw [← h2, ← hu]
      show (algebraMap w309906 F) (u * ϖ ^ 2) = algebraMap w309906 F ϖ * algebraMap w309906 F (ϖ * u)
      rw [map_mul, map_mul, map_pow]
      ring
    have w867788 := w533946 δ Δ hδ hΔ w309906 w486039 w342921 w654061
    have w162789 : w300133 (map (IsLocalRing.residue w878349) (map ι w486039)) := by
      rw [map_map, ← IsLocalRing.ResidueField.map_comp_residue, ← map_map]
      exact w954918 _ _ w867788
    have h1 := hR _ (key.2 w162789)
    rwa [w365541] at h1

end w439130.w705092.w151119.w512191
