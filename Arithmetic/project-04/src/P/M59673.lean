import P.M83913

noncomputable section

open MvPolynomial

namespace w439130.w705092.w541206.v476208

private theorem w021940 {K σ : Type} [Field K] (J : Ideal (MvPolynomial σ K)) (z : σ → K)
    (w513829 : J ≤ RingHom.ker (eval z))
    (w315002 : ∀ b : σ → DualNumber K, (∀ i, (b i).fst = z i) → (∀ p ∈ J, aeval b p = 0) →
      ∀ i, (b i).snd = 0) :
    RingHom.ker (eval z) ≤ J ⊔ RingHom.ker (eval z) ^ 2 := by
  set M := RingHom.ker (eval z)
  set I := J ⊔ M ^ 2
  have hI : ∀ a ∈ I, aeval z a = 0 := fun a ha => by
    simpa [M] using (sup_le w513829 (Ideal.pow_le_self two_ne_zero) : I ≤ M) ha
  set ev : (MvPolynomial σ K ⧸ I) →ₐ[K] K := Ideal.Quotient.liftₐ I (aeval z) hI
  have w000881 : ∀ f, ev (Ideal.Quotient.mk I f) = eval z f := fun f => by
    change aeval z f = eval z f
    simp
  have hsq : ∀ u v, ev u = 0 → ev v = 0 → u * v = 0 := by
    intro u v hu w573381
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [w000881] at hu w573381
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_right (pow_two M ▸ Ideal.mul_mem_mul (RingHom.mem_ker.2 hu) (RingHom.mem_ker.2 w573381))
  intro f hf
  by_contra hfI
  set x := Ideal.Quotient.mk I f
  have hx : x ∉ K ∙ (1 : MvPolynomial σ K ⧸ I) := by
    intro h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
    have hc0 : c = 0 := by
      have := congrArg ev hc
      rwa [map_smul, map_one, smul_eq_mul, mul_one, w000881, RingHom.mem_ker.1 hf] at this
    exact hfI (Ideal.Quotient.eq_zero_iff_mem.1 (by show x = 0; rw [← hc, hc0, zero_smul]))
  obtain ⟨φ, w827762, hφ1⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have w612196 : φ 1 = 0 := by
    have : φ 1 ∈ (K ∙ (1 : MvPolynomial σ K ⧸ I)).map φ :=
      Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self 1)
    simpa [hφ1] using this
  have w740481 : ∀ u v, φ (u * v) = ev u * φ v + ev v * φ u := by
    intro u v
    have h0 := hsq (u - algebraMap K _ (ev u)) (v - algebraMap K _ (ev v)) (by simp) (by simp)
    have key : u * v = algebraMap K _ (ev u) * v + algebraMap K _ (ev v) * u -
        algebraMap K _ (ev u * ev v) * 1 := by
      rw [map_mul]; linear_combination h0
    rw [key, map_sub, map_add, ← Algebra.smul_def, ← Algebra.smul_def, ← Algebra.smul_def,
      map_smul, map_smul, map_smul, w612196, smul_zero, sub_zero, smul_eq_mul, smul_eq_mul]
  let l : (MvPolynomial σ K ⧸ I) →ₗ[K] DualNumber K :=
    (TrivSqZeroExt.inlAlgHom K K K).toLinearMap ∘ₗ ev.toLinearMap + TrivSqZeroExt.inrHom K K ∘ₗ φ
  have hl : ∀ u, (l u).fst = ev u ∧ (l u).snd = φ u := fun u => by simp [l]
  let ψ : (MvPolynomial σ K ⧸ I) →ₐ[K] DualNumber K := AlgHom.ofLinearMap l
    (TrivSqZeroExt.ext (by simp [hl]) (by simp [hl, w612196]))
    (fun u v => TrivSqZeroExt.ext (by simp [hl]) (by simp [hl, w740481, TrivSqZeroExt.snd_mul]; ring))
  set ψ' := ψ.comp (Ideal.Quotient.mkₐ K I)
  have hsnd := w315002 (fun i => ψ' (X i)) (fun i => by simp [ψ', ψ, hl, w000881])
    (fun p hp => by
      rw [show (aeval fun i => ψ' (X i)) = ψ' from (aeval_unique ψ').symm]
      simp only [ψ', AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left hp), map_zero])
  have hψ : ψ' = (TrivSqZeroExt.inlAlgHom K K K).comp (aeval z) := by
    refine MvPolynomial.algHom_ext fun i => TrivSqZeroExt.ext ?_ ?_
    · simp [ψ', ψ, hl, w000881]
    · simpa using hsnd i
  apply w827762
  have := congrArg (fun t => (t f).snd) hψ
  simpa [ψ', ψ, hl, x] using this

private theorem w780245 {A : Type} [CommRing A] [IsNoetherianRing A]
    {J M : Ideal A} [hM : M.IsMaximal] (w513829 : J ≤ M) (h : M ≤ J ⊔ M ^ 2) : M ∈ J.minimalPrimes := by
  set f := Ideal.Quotient.mk J
  have hfg : (M.map f).FG := IsNoetherian.noetherian _
  have w094532 : IsIdempotentElem (M.map f) := by
    refine le_antisymm Ideal.mul_le_right ?_
    calc M.map f ≤ (J ⊔ M ^ 2).map f := Ideal.map_mono h
      _ = M.map f * M.map f := by
        rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, pow_two, Ideal.map_mul]
  obtain ⟨e, he, w262441⟩ := (Ideal.isIdempotentElem_iff_of_fg _ hfg).1 w094532
  have w526117 : e ∈ M.map f := w262441 ▸ Submodule.mem_span_singleton_self e
  obtain ⟨a, haM, rfl⟩ := (Ideal.mem_map_iff_of_surjective f Ideal.Quotient.mk_surjective).1 w526117
  refine ⟨⟨hM.isPrime, w513829⟩, fun Q ⟨hQ, w417636⟩ w187120 => ?_⟩
  have h1 : a * (1 - a) ∈ Q := w417636 <| Ideal.Quotient.eq_zero_iff_mem.1 <| by
    rw [map_mul, map_sub, map_one, mul_sub, mul_one, he.eq, sub_self]
  have h2 : 1 - a ∉ Q := fun h => hM.ne_top <| (Ideal.eq_top_iff_one _).2 <| by
    simpa using M.add_mem haM (w187120 h)
  have w468052 : a ∈ Q := (hQ.mem_or_mem h1).resolve_right h2
  intro x hx
  have hx' : f x ∈ Ideal.span {f a} := by
    have := Ideal.mem_map_of_mem f hx
    rwa [w262441] at this
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hx'
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  have hJ' : c * a - x ∈ J := Ideal.Quotient.eq.1 (by rw [map_mul]; exact hc)
  simpa using Q.sub_mem (Q.mul_mem_left c w468052) (w417636 hJ')

private theorem w368063 {R K σ τ : Type} [CommRing R] [Field K] [Algebra R K] [Finite σ]
    (P : τ → MvPolynomial σ R) (m : MvPolynomial σ R)
    (w315002 : ∀ b b' : σ → DualNumber K, (∀ i, (b i).fst = (b' i).fst) → IsUnit (aeval b m) →
      (∀ i, aeval b (P i) = 0 ∧ aeval b' (P i) = 0) → b = b') :
    {b : σ → K | aeval b m ≠ 0 ∧ ∀ i, aeval b (P i) = 0}.Finite := by
  set S := {b : σ → K | aeval b m ≠ 0 ∧ ∀ i, aeval b (P i) = 0}
  set J : Ideal (MvPolynomial σ K) := Ideal.span (Set.range fun i => map (algebraMap R K) (P i))
  have w276914 : ∀ z ∈ S, J ≤ RingHom.ker (eval z) := fun z hz => Ideal.span_le.2 <| by
    rintro _ ⟨i, rfl⟩
    simpa [RingHom.mem_ker, eval_map, ← aeval_def] using hz.2 i
  have hinl : ∀ (z : σ → K) (p : MvPolynomial σ R),
      aeval (fun i => (TrivSqZeroExt.inl (z i) : DualNumber K)) p = TrivSqZeroExt.inl (aeval z p) := by
    intro z p
    induction p using MvPolynomial.induction_on with
    | C r => simp only [aeval_C]; rfl
    | add p q hp hq => simp [hp, hq, TrivSqZeroExt.inl_add]
    | mul_X p i hp => simp [hp, TrivSqZeroExt.inl_mul]
  have w159613 : ∀ z ∈ S, RingHom.ker (eval z) ∈ J.minimalPrimes := by
    intro z hz
    have : (RingHom.ker (eval z : MvPolynomial σ K →+* K)).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective _ fun c => ⟨C c, eval_C c⟩
    refine w780245 (w276914 z hz) (w021940 J z (w276914 z hz) ?_)
    intro b hb w841186 i
    have h := w315002 (fun i => TrivSqZeroExt.inl (z i)) b (fun i => by simp [hb i])
      (by rw [hinl, TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_inl]
          exact isUnit_iff_ne_zero.2 hz.1)
      (fun i => ⟨by rw [hinl, hz.2 i, TrivSqZeroExt.inl_zero],
        by rw [← aeval_map_algebraMap K]; exact w841186 _ (Ideal.subset_span ⟨i, rfl⟩)⟩)
    rw [← h]
    simp
  have hinj : Set.InjOn (fun z : σ → K => RingHom.ker (eval z)) S := by
    intro z _ z' _ h
    funext i
    have hi : X i - C (z i) ∈ RingHom.ker (eval z') := by
      rw [← show RingHom.ker (eval z) = RingHom.ker (eval z') from h]
      simp [RingHom.mem_ker]
    simpa [RingHom.mem_ker, sub_eq_zero, eq_comm] using hi
  exact Set.Finite.of_finite_image ((Ideal.finite_minimalPrimes_of_isNoetherianRing _ J).subset
    (by rintro _ ⟨z, hz, rfl⟩; exact w159613 z hz)) hinj

private theorem w923873 {R K σ τ : Type} [CommRing R] [Field K] [IsAlgClosed K]
    [Algebra R K] [Finite σ] (P : τ → MvPolynomial σ R) (m : MvPolynomial σ R) (Z : Finset (σ → K))
    (w512847 : ∀ b, b ∈ Z ↔ aeval b m ≠ 0 ∧ ∀ i, aeval b (P i) = 0) :
    ∃ T : Finset K, ∀ R' : Subalgebra R K, (T : Set K) ⊆ R' → ∀ (L : Type) [Field L] (ρ : R' →+* L)
      (b : σ → L), m.eval₂ (ρ.comp (algebraMap R R')) b ≠ 0 →
        (∀ i, (P i).eval₂ (ρ.comp (algebraMap R R')) b = 0) →
          ∃ z : σ → R', (fun i => (z i : K)) ∈ Z ∧ b = ρ ∘ z := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  set J : Ideal (MvPolynomial σ K) := Ideal.span (Set.range fun i => map (algebraMap R K) (P i))
  have key : ∀ c : Z → σ, ∃ (N : ℕ) (q : τ →₀ MvPolynomial σ K),
      (map (algebraMap R K) m * ∏ z : Z, (X (c z) - C ((z : σ → K) (c z)))) ^ N =
        q.sum fun i a => a * map (algebraMap R K) (P i) := by
    intro c
    have hmem : map (algebraMap R K) m * ∏ z : Z, (X (c z) - C ((z : σ → K) (c z))) ∈ J.radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
      intro x hx
      have hP : ∀ i, aeval x (P i) = 0 := fun i => by
        have := hx _ (Ideal.subset_span ⟨i, rfl⟩)
        rwa [aeval_map_algebraMap] at this
      rw [map_mul]
      by_cases hm : aeval x m = 0
      · rw [aeval_map_algebraMap, hm, zero_mul]
      · have w859824 : x ∈ Z := (w512847 x).2 ⟨hm, hP⟩
        rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ ⟨x, w859824⟩) (by simp), mul_zero]
    obtain ⟨N, hN⟩ := hmem
    obtain ⟨q, hq⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hN
    exact ⟨N, q, by rw [← hq]; rfl⟩
  choose N q hq using key
  let T : Set K := (⋃ z ∈ (Z : Set (σ → K)), Set.range z) ∪
    ⋃ c : Z → σ, ⋃ i ∈ (q c).support, ((q c i).coeffs : Set K)
  have hT : T.Finite := by
    refine Set.Finite.union (Set.Finite.biUnion Z.finite_toSet fun z _ => Set.finite_range z) ?_
    exact Set.finite_iUnion fun c => Set.Finite.biUnion (q c).support.finite_toSet fun i _ =>
      (q c i).coeffs.finite_toSet
  refine ⟨hT.toFinset, ?_⟩
  intro R' hR' L _ ρ b hm hP
  rw [Set.Finite.coe_toFinset] at hR'
  have w721131 : ∀ z ∈ Z, ∀ j, z j ∈ R' := fun z hz j =>
    hR' (Or.inl (Set.mem_biUnion (Finset.mem_coe.2 hz) ⟨j, rfl⟩))
  let pt : Z → σ → R' := fun z j => ⟨(z : σ → K) j, w721131 z z.2 j⟩
  by_contra w713276
  have hne' : ∀ z : Z, ∃ j, b j ≠ ρ (pt z j) := by
    intro z
    by_contra w264725
    push Not at w264725
    exact w713276 ⟨pt z, z.2, funext w264725⟩
  choose c hc using hne'
  have hlift : ∀ i, ∃ Q : MvPolynomial σ R', map (algebraMap R' K) Q = q c i := by
    intro i
    have : q c i ∈ Set.range (map (algebraMap R' K)) := by
      rw [mem_range_map_iff_coeffs_subset]
      intro a ha
      by_cases hi : i ∈ (q c).support
      · exact ⟨⟨a, hR' (Or.inr (Set.mem_iUnion.2 ⟨c, Set.mem_biUnion hi ha⟩))⟩, rfl⟩
      · rw [Finsupp.notMem_support_iff.1 hi] at ha
        simp at ha
    exact this
  choose Q hQ using hlift
  have hRK : (algebraMap R' K).comp (algebraMap R R') = algebraMap R K :=
    (IsScalarTower.algebraMap_eq R R' K).symm
  have w759487 : (map (algebraMap R R') m * ∏ z : Z, (X (c z) - C (pt z (c z)))) ^ N c =
      ∑ i ∈ (q c).support, Q i * map (algebraMap R R') (P i) := by
    apply map_injective (algebraMap R' K) Subtype.val_injective
    have w728137 : ∏ z : Z, map (algebraMap R' K) (X (c z) - C (pt z (c z))) =
        ∏ z : Z, (X (c z) - C ((z : σ → K) (c z))) :=
      Finset.prod_congr rfl fun z _ => by simp [pt]
    rw [map_pow, map_mul, map_prod, map_sum, map_map, hRK, w728137, hq c, Finsupp.sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hQ, map_map, hRK]
  have w000881 := congrArg (eval₂Hom ρ b) w759487
  simp only [map_pow, map_mul, map_prod, map_sum, map_sub, coe_eval₂Hom, eval₂_map, eval₂_X,
    eval₂_C, hP, mul_zero, Finset.sum_const_zero] at w000881
  rcases mul_eq_zero.1 (pow_eq_zero_iff'.1 w000881).1 with h | h
  · exact hm h
  · obtain ⟨z, -, hz⟩ := Finset.prod_eq_zero_iff.1 h
    exact hc z (sub_eq_zero.1 hz)

theorem w297056 : w428741 := by
  intro R K σ τ _ _ _ _ _ _ P m w315002
  have hfin := w368063 P m w315002
  have w512847 : ∀ b, b ∈ hfin.toFinset ↔ aeval b m ≠ 0 ∧ ∀ i, aeval b (P i) = 0 := fun b => by simp
  obtain ⟨T, hT⟩ := w923873 P m hfin.toFinset w512847
  exact ⟨hfin.toFinset, T, w512847, hT⟩

end w439130.w705092.w541206.v476208
