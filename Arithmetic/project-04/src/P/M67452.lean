import Mathlib
set_option autoImplicit false
noncomputable section
namespace w258468.w758792.S
open MvPolynomial Set Module
open scoped IntermediateField.algebraAdjoinAdjoin
theorem w814766 (k : Type) {R S : Type} [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra R S] [Algebra k S] [IsScalarTower k R S] [Algebra.FiniteType k S] (q : Ideal S) [q.IsPrime]
    (h : IsOpen {(⟨q.map (Ideal.Quotient.mk ((q.under R).map (algebraMap R S))), inferInstance⟩ : PrimeSpectrum _)}) : Algebra.WeaklyQuasiFiniteAt R q :=
  have := Algebra.QuasiFiniteAt.of_isOpen_singleton (R := k) _ h
  Algebra.QuasiFinite.of_restrictScalars k _ _

variable {k ι : Type} [Field k] [IsAlgClosed k] [Fintype ι]

theorem w697896 (R : Type) [CommRing R] [Algebra k R] [Algebra R (MvPolynomial ι k)] [IsScalarTower k R (MvPolynomial ι k)] {T : Set (MvPolynomial ι k)}
    (h : T ⊆ range (algebraMap R _)) {x : ι → k} (m : ∀ A ∈ T, eval x A = 0) {u : MvPolynomial ι k} (u0 : eval x u ≠ 0) (u1 : ∀ x', (∀ A ∈ T, eval x' A = 0) → eval x' u ≠ 0 → x' = x) :
    ∃ r, eval x r ≠ 0 ∧ IsIntegral R r ∧ ∀ s, ∃ n, IsIntegral R (r ^ n * s) := by
  have := Algebra.FiniteType.of_restrictScalars_finiteType k R (MvPolynomial ι k)
  have : Algebra.WeaklyQuasiFiniteAt R (vanishingIdeal k {x}) := by
    refine w814766 k _ ?_
    refine (PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ u)).isOpen |> (congrArg IsOpen (Set.ext fun Q => ⟨fun q => PrimeSpectrum.ext ?_, ?_⟩)).mp
    · have e : vanishingIdeal k {x} = Q.asIdeal.comap (Ideal.Quotient.mk _) := Ideal.IsMaximal.eq_of_le inferInstance (Ideal.IsPrime.ne_top inferInstance) fun s a =>
        (Ideal.IsPrime.mem_or_mem inferInstance ((Ideal.IsPrime.radical inferInstance).le ((vanishingIdeal_zeroLocus_eq_radical (K := k) _).le fun x' b => by
          rw [map_mul, mul_eq_zero, or_iff_not_imp_left]
          refine fun c => u1 x' (fun A t => b A ?_) c ▸ a x rfl
          obtain ⟨r, rfl⟩ := h t
          rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem (algebraMap R _) (Ideal.mem_comap.2 ((mem_vanishingIdeal_singleton_iff x _).2 (m _ t))))]
          exact zero_mem _))).resolve_left q
      exact ((congrArg (Ideal.map _) e).trans (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _)).symm
    · rintro rfl q
      exact u0 ((Ideal.mem_quotient_iff_mem Ideal.map_comap_le).1 q x rfl)
  obtain ⟨r, a, b⟩ := Algebra.zariskisMainProperty_iff.1 (Algebra.ZariskisMainProperty.of_finiteType_of_weaklyQuasiFiniteAt (R := R) (vanishingIdeal k {x}))
  exact ⟨r, fun z => a ((mem_vanishingIdeal_singleton_iff _ _).2 z), b⟩

theorem v044035 {K : Type} [Field K] [Algebra k K] [Algebra (MvPolynomial ι k) K] [IsScalarTower k (MvPolynomial ι k) K] [IsFractionRing (MvPolynomial ι k) K] {δ B : ℕ}
    (fd : ∀ g : ι → MvPolynomial ι k, (∀ i, (g i).totalDegree ≤ δ) → AlgebraicIndependent k (algebraMap _ K ∘ g) → finrank (IntermediateField.adjoin k (range (algebraMap _ K ∘ g))) K ≤ B)
    (no : ∀ T : Finset (MvPolynomial ι k), ∃ (n : ℕ) (y : Fin n → K), AlgebraicIndependent k y ∧ (∀ i, y i ∈ Submodule.span k (range fun t : T => algebraMap _ K t.1)) ∧
      ∀ t : T, IsIntegral (Algebra.adjoin k (range y)) (algebraMap _ K t.1)) {T : Set (MvPolynomial ι k)} (d : ∀ A ∈ T, A.totalDegree ≤ δ) (P : Finset (ι → k))
    (h : ∀ x ∈ P, (∀ A ∈ T, eval x A = 0) ∧ ∃ u, eval x u ≠ 0 ∧ ∀ x', (∀ A ∈ T, eval x' A = 0) → eval x' u ≠ 0 → x' = x) : P.card ≤ B := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | ⟨x₀, m₀⟩
  · exact B.zero_le
  obtain ⟨T₀, t0, t1⟩ := (Submodule.fg_span_iff_fg_span_finset_subset T).1 (IsNoetherian.noetherian (Ideal.span T))
  obtain ⟨n, y, w465623, sp, int⟩ := no T₀
  have : ∀ i, ∃ g : MvPolynomial ι k, (g.totalDegree ≤ δ ∧ ∀ x ∈ P, eval x g = 0) ∧ algebraMap _ K g = y i := fun i => by
    obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (sp i)
    refine ⟨∑ t, c t • t.1, ⟨totalDegree_finsetSum_le fun t _ => (totalDegree_smul_le _ _).trans (d _ (t0 t.2)), fun x m => ?_⟩, ?_⟩
    · rw [map_sum]
      exact Finset.sum_eq_zero fun t _ => by rw [smul_eval, (h x m).1 _ (t0 t.2), mul_zero]
    · rw [← e, map_sum]
      exact Finset.sum_congr rfl fun t _ => map_smul (IsScalarTower.toAlgHom k (MvPolynomial ι k) K) _ _
  choose g hg gy using this
  let φ := (aeval g).comp w465623.aevalEquiv.symm.toAlgHom
  let _ := φ.toRingHom.toAlgebra
  have : IsScalarTower k (Algebra.adjoin k (range y)) (MvPolynomial ι k) := .of_algebraMap_eq fun c => (φ.commutes c).symm
  have : IsScalarTower (Algebra.adjoin k (range y)) (MvPolynomial ι k) K := .of_algebraMap_eq (w465623.aevalEquiv.surjective.forall.2 fun p => by
    rw [w465623.algebraMap_aevalEquiv, show algebraMap _ (MvPolynomial ι k) (w465623.aevalEquiv p) = aeval g p from congrArg (aeval g) (w465623.aevalEquiv.symm_apply_apply p),
      ← aeval_algebraMap_apply, show algebraMap _ K ∘ g = y from funext gy])
  have := FaithfulSMul.tower_bot (Algebra.adjoin k (range y)) (MvPolynomial ι k) K
  have := IsIntegrallyClosed.of_equiv w465623.aevalEquiv.toRingEquiv
  choose! u u0 u1 using fun x m => (h x m).2
  choose! r w575353 r1 r2 using fun x m => w697896 (integralClosure (Algebra.adjoin k (range y)) (MvPolynomial ι k)) (T := T₀)
    (fun t a => ⟨⟨t, isIntegral_algebraMap_iff.1 (int ⟨t, a⟩)⟩, rfl⟩) (fun A a => (h x m).1 A (t0 a)) (u0 x m) fun x' a => u1 x m x' fun A b =>
      (Ideal.span_le (I := RingHom.ker (eval x'))).2 a (t1.le (Ideal.subset_span b))
  have : Algebra.IsAlgebraic (Algebra.adjoin k (range y)) (MvPolynomial ι k) := ⟨fun s => (r2 x₀ m₀ s).elim fun j a => IsAlgebraic.of_mul
    (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero j fun z => w575353 x₀ m₀ (by rw [z, map_zero]))) ((isIntegral_trans _ (r1 x₀ m₀)).pow j).isAlgebraic (isIntegral_trans _ a).isAlgebraic⟩
  obtain ⟨e⟩ : Nonempty (ι ≃ Fin n) := by
    have := trdeg_add_eq k (Algebra.adjoin k (range y)) (A := MvPolynomial ι k)
    rw [trdeg_eq_zero (A := MvPolynomial ι k), add_zero, ← w465623.aevalEquiv.trdeg_eq, trdeg_of_isDomain, trdeg_of_isDomain, Cardinal.lift_id, Cardinal.lift_id] at this
    exact Cardinal.eq.1 this.symm
  have w445233 : algebraMap _ K ∘ g ∘ e = y ∘ e := funext fun i => gy _
  have le := fd (g ∘ e) (fun i => (hg _).1) (w445233 ▸ w465623.comp _ e.injective)
  rw [w445233, e.surjective.range_comp] at le
  have := IsLocalization.isAlgebraic K (nonZeroDivisors (MvPolynomial ι k))
  have := Algebra.IsAlgebraic.trans (Algebra.adjoin k (range y)) (MvPolynomial ι k) K
  have := IntermediateField.isAlgebraic_adjoin_iff_top.2 this
  have := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors (MvPolynomial ι k))
  have := Algebra.EssFiniteType.comp k (MvPolynomial ι k) K
  have := Algebra.EssFiniteType.of_comp k (IntermediateField.adjoin k (range y)) K
  have : FiniteDimensional (IntermediateField.adjoin k (range y)) K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  choose! j hj using fun x m => r2 x m (u x)
  obtain ⟨c, hc⟩ : ∃ c : P → k, Function.Injective c := ⟨_, (Infinite.natEmbedding k).injective.comp (Fin.val_injective.comp P.equivFin.injective)⟩
  obtain ⟨w, w247127, w187560⟩ : ∃ w, IsIntegral (Algebra.adjoin k (range y)) w ∧ ∀ x : P, eval x.1 w = c x :=
    ⟨∑ x : P, (c x / eval x.1 (r x ^ j x * u x)) • (r x ^ j x * u x), IsIntegral.sum _ fun x _ => (isIntegral_trans _ (hj x x.2)).smul _, fun x => by
      rw [map_sum, Finset.sum_eq_single x (fun x' _ ne => by
        rw [smul_eval, map_mul (eval x.1), not_not.1 fun a => ne (Subtype.ext (u1 x' x'.2 x (h x x.2).1 a).symm), mul_zero, mul_zero]) (by simp), smul_eval,
        div_mul_cancel₀ _ (by rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero _ (w575353 x x.2)) (u0 x x.2))]⟩
  have w097175 := minpoly.monic w247127
  refine le_trans ?_ ((minpoly.natDegree_le (algebraMap _ K w)).trans le)
  rw [minpoly.isIntegrallyClosed_eq_field_fractions _ K w247127, w097175.natDegree_map, ← w097175.natDegree_map ((eval 0).comp w465623.aevalEquiv.symm.toRingEquiv.toRingHom),
    ← Fintype.card_coe, ← Finset.card_univ, ← Finset.card_image_of_injective _ hc]
  refine Polynomial.card_le_degree_of_subset_roots fun a m => ?_
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 m
  have := congrArg (eval x.1) (minpoly.aeval (Algebra.adjoin k (range y)) w)
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, w187560, map_zero] at this
  rw [Polynomial.mem_roots (w097175.map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map, ← this]
  refine congrArg (Polynomial.eval₂ · _ _) (RingHom.ext fun a => ?_)
  exact (DFunLike.congr_fun (algHom_ext fun i => by simp [(hg i).2 x x.2] : (aeval 0 : _ →ₐ[k] k) = (aeval x.1).comp (aeval g)) _)

theorem v379607 {α : Type} {s : Set α} {B : ℕ} (h : ∀ P : Finset α, ↑P ⊆ s → P.card ≤ B) : s.encard ≤ B := not_lt.1 fun l => by
  obtain ⟨t, a, b⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt l)
  lift t to Finset α using finite_of_encard_eq_coe (k := B + 1) b
  rw [encard_coe_eq_coe_finsetCard] at b
  exact (h t a).not_gt (Nat.lt_of_succ_le (by exact_mod_cast b.ge))
end w258468.w758792.S
