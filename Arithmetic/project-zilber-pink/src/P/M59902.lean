import P.M83445

set_option autoImplicit false
noncomputable section
namespace w175273.G
open MvPolynomial Filter Topology
attribute [local instance] FractionRing.liftAlgebra

theorem w318352 {p : Polynomial ℂ} (m : p.Monic) {t : ℂ} (h : p.eval t = 0) : ‖t‖ ≤ 1 + ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ := by
  have s : 0 ≤ ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine (le_total ‖t‖ 1).elim (fun a => by linarith) fun a => le_add_of_nonneg_of_le zero_le_one
    (le_of_mul_le_mul_right ?_ (pow_pos (one_pos.trans_le a) p.natDegree))
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, one_mul, add_eq_zero_iff_neg_eq] at h
  conv_lhs => rw [← norm_pow, ← h, norm_neg, ← norm_mul, Finset.mul_sum]
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun k hk => ?_
  rw [mul_left_comm, ← pow_succ', norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ a (Finset.mem_range.1 hk)) (norm_nonneg _)

variable {Y R : Type} {n : ℕ} [CommRing R] [Algebra ℂ R] {ev : Y → R →ₐ[ℂ] ℂ} {x : Fin n → R}
  (h1 : ∀ (φ : R) (z : Option (Fin n) → ℂ), (∀ f : MvPolynomial (Option (Fin n)) ℂ, aeval (fun o => o.elim φ x) f = 0 → aeval z f = 0) →
    ∃ y, ∀ o, ev y (o.elim φ x) = z o) (h2 : ∀ (φ : R) y y', (∀ i, ev y (x i) = ev y' (x i)) → ev y φ = ev y' φ)
  (h3 : ∀ (φ : R) (ρ : ℝ), ∃ b, ∀ y, (∀ i, ‖ev y (x i)‖ ≤ ρ) → ‖ev y φ‖ ≤ b)
include h1 h2 in
theorem v224196 {Ω : Type} [Field Ω] (τ τ' : R →+* Ω) (c : τ.comp (algebraMap ℂ R) = τ'.comp (algebraMap ℂ R)) (e : ∀ i, τ (x i) = τ' (x i))
    (φ : R) : τ' φ = τ φ := by
    let Φ := eval₂Hom (τ.comp (algebraMap ℂ R)) fun o : Option (Option (Fin n)) => o.elim (τ' φ) fun o => τ (o.elim φ x)
    have := RingHom.ker_isPrime Φ
    have m : X none - X (some none) ∈ RingHom.ker Φ := (IsPrime.vanishingIdeal_zeroLocus (K := ℂ) _).le fun z hz => by
      obtain ⟨y, a⟩ := h1 φ (z ∘ some) fun f h => (aeval_rename _ _ _).symm.trans (hz _ (by
        rw [RingHom.mem_ker, eval₂Hom_rename, ← map_zero τ, ← h, map_aeval]; rfl))
      obtain ⟨y', a'⟩ := h1 φ (z ∘ Option.map some) fun f h => (aeval_rename _ _ _).symm.trans (hz _ (by
        rw [RingHom.mem_ker, eval₂Hom_rename, ← map_zero τ', ← h, map_aeval, c]
        exact congrArg (eval₂Hom _ · f) (funext fun o => o.rec rfl e)))
      rw [map_sub, aeval_X, aeval_X, sub_eq_zero]
      exact (a' none).symm.trans ((h2 φ _ _ fun i => (a' (some i)).trans (a (some i)).symm).trans (a none))
    simpa [Φ, sub_eq_zero] using m
include h1 h3 in
theorem int (sp : w810138.F.w701412) [IsDomain R] {s : ℕ} [Algebra (MvPolynomial (Fin s) ℂ) R] [IsScalarTower ℂ (MvPolynomial (Fin s) ℂ) R]
    [FaithfulSMul (MvPolynomial (Fin s) ℂ) R] (w596062 : ∀ i, IsIntegral (MvPolynomial (Fin s) ℂ) (x i))
    (w355409 : ∀ i, ∃ q : MvPolynomial _ ℂ, algebraMap (MvPolynomial (Fin s) ℂ) R (X i) = aeval x q) (φ : R) : IsIntegral (MvPolynomial (Fin s) ℂ) φ := by
    set w := algebraMap (MvPolynomial (Fin s) ℂ) R
    have e1 : ∀ y, (ev y).toRingHom.comp w = eval fun i => ev y (w (X i)) := fun y =>
      ringHom_ext (fun c => (congrArg (ev y) (IsScalarTower.algebraMap_apply _ _ _ c).symm).trans (((ev y).commutes c).trans (eval_C c).symm))
        fun i => (eval_X (f := fun i => ev y (w (X i))) i).symm
    choose p p1 p2 using w596062
    have w042049 : ∀ y i, ((p i).map (eval fun i => ev y (w (X i)))).eval (ev y (x i)) = 0 := fun y i => by
      have := congrArg (ev y).toRingHom (p2 i)
      rwa [Polynomial.hom_eval₂, map_zero, e1, Polynomial.eval₂_eq_eval_map] at this
    obtain ⟨β, hβ⟩ := exists_continuous_forall_mem_convex_of_local_const (t := fun v => ⋂ y ∈ {y | (fun i => ev y (w (X i))) = v},
      Set.Ici ‖ev y φ‖) (fun v => convex_iInter₂ fun _ _ => convex_Ici _) fun v => by
      have c : Continuous fun v => ∑ i, (1 + ∑ k ∈ Finset.range (p i).natDegree, ‖eval v ((p i).coeff k)‖) :=
        continuous_finset_sum _ fun _ _ => continuous_const.add (continuous_finset_sum _ fun _ _ => (continuous_eval _).norm)
      obtain ⟨b, hb⟩ := h3 φ _
      refine ⟨b, (c.continuousAt.eventually_lt_const (lt_add_one _)).mono fun v' u => Set.mem_iInter₂.2 fun y e => hb y fun i => ?_⟩
      subst e
      refine (w318352 ((p1 i).map _) (w042049 y i)).trans (le_trans ?_ u.le)
      simp only [(p1 i).natDegree_map, Polynomial.coeff_map]
      exact Finset.single_le_sum (f := fun i => 1 + ∑ k ∈ Finset.range (p i).natDegree, ‖eval _ ((p i).coeff k)‖)
        (fun _ _ => by positivity) (Finset.mem_univ i)
    let B := Algebra.adjoin (MvPolynomial (Fin s) ℂ) (Set.range fun o : Option (Fin n) => o.elim φ x)
    let u : Option (Fin n) → B := fun o => ⟨_, Algebra.subset_adjoin ⟨o, rfl⟩⟩
    have : Algebra.FiniteType (MvPolynomial (Fin s) ℂ) B := Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
    refine (w581521.w964983.v715206.w760421 sp (fun _ _ e => FaithfulSMul.algebraMap_injective _ R (congrArg Subtype.val e)) (x := u none) one_ne_zero β.continuous
      fun ψ v e _ => ?_).map B.val
    let ψ' : B →ₐ[ℂ] ℂ := ⟨ψ, fun c => (congrArg ψ (IsScalarTower.algebraMap_apply _ _ _ c)).trans ((e _).trans (eval_C c))⟩
    have a : ∀ f : MvPolynomial _ ℂ, (aeval u f).1 = aeval (fun o => o.elim φ x) f := fun f => comp_aeval_apply u (B.val.restrictScalars ℂ) f
    obtain ⟨y, b⟩ := h1 φ (fun o => ψ (u o)) fun f h => (comp_aeval_apply u ψ' f).symm.trans
      ((congrArg ψ' (Subtype.ext ((a f).trans h))).trans (map_zero _))
    refine (congrArg norm (b none)).ge.trans (Set.mem_iInter₂.1 (hβ v) y (funext fun i => ?_))
    obtain ⟨q, c⟩ := w355409 i
    replace c := c.trans (aeval_rename some (fun o : Option (Fin n) => o.elim φ x) q).symm
    rw [c, comp_aeval_apply, show (fun o => ev y (Option.elim o φ x)) = fun o => ψ' (u o) from funext b, ← comp_aeval_apply,
      show aeval u (rename some q) = algebraMap (MvPolynomial (Fin s) ℂ) B (X i) from Subtype.ext ((a _).trans c.symm)]
    exact (e _).trans (eval_X i)
include h1 h2 in
theorem v894845 (P : Type) [CommRing P] [IsDomain P] [CharZero P] [IsDomain R] [Algebra ℂ P] [Algebra P R] [IsScalarTower ℂ P R]
    [FaithfulSMul P R] [Algebra.IsIntegral P R] : Module.rank P R ≤ Module.finrank (FractionRing P) (FractionRing R) := by
  let K := IntermediateField.adjoin (FractionRing P) (Set.range fun i => algebraMap R (FractionRing R) (x i))
  have : FiniteDimensional _ K := IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
  have : IsPurelyInseparable K (FractionRing R) := (isPurelyInseparable_iff_subsingleton_emb _ _).2 ⟨fun σ σ' => by
    have k : ∀ a ∈ K, σ' a = σ a := fun a m => (σ'.commutes ⟨a, m⟩).trans (σ.commutes ⟨a, m⟩).symm
    refine AlgHom.coe_ringHom_injective (IsFractionRing.ringHom_ext (A := R) (v224196 h1 h2 (σ'.toRingHom.comp (algebraMap _ _))
      (σ.toRingHom.comp (algebraMap _ _)) (RingHom.ext fun c => k _ ?_) fun i => k _ (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)))
    rw [IsScalarTower.algebraMap_apply ℂ P R, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply _ (FractionRing P)]
    exact K.algebraMap_mem _⟩
  have := Module.Finite.of_surjective K.val.toLinearMap (IsPurelyInseparable.surjective_algebraMap_of_isSeparable K _)
  exact ((Algebra.IsAlgebraic.rank_fractionRing P R).symm.trans (Module.finrank_eq_rank _ _).symm).le
include h1 h2 h3 in
theorem w113692 (sp : w810138.F.w701412) [IsDomain R] : Algebra.FiniteType ℂ R := by
  obtain ⟨s, w, w247127, w187560, w850106⟩ : ∃ (s : ℕ) (w : MvPolynomial (Fin s) ℂ →ₐ[ℂ] R), Function.Injective w ∧
      (∀ i, w.toRingHom.IsIntegralElem (x i)) ∧ ∀ i, ∃ q : MvPolynomial _ ℂ, w (X i) = aeval x q := by
    obtain ⟨I, ι, i0, w674330, w399631⟩ : ∃ (I : Ideal (MvPolynomial (Fin n) ℂ)) (ι : (_ ⧸ I) →ₐ[ℂ] R), I ≠ ⊤ ∧ Function.Injective ι ∧
      ∀ q, ι (Ideal.Quotient.mk I q) = aeval x q := ⟨_, _, RingHom.ker_ne_top _, Ideal.kerLiftAlg_injective _, Ideal.kerLiftAlg_mk _⟩
    obtain ⟨s, -, g, g1, g2⟩ := exists_integral_inj_algHom_of_quotient I i0
    refine ⟨s, ι.comp g, w674330.comp g1, fun i => (g2 (Ideal.Quotient.mk _ (X i))).imp fun p h => ⟨h.1, ?_⟩,
      fun i => (Ideal.Quotient.mk_surjective (g (X i))).imp fun q e => (congrArg ι e.symm).trans (w399631 q)⟩
    have := congrArg ι.toRingHom h.2
    rw [Polynomial.hom_eval₂, map_zero] at this
    rwa [← aeval_X (R := ℂ) x i, ← w399631]
  let _ := w.toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin s) ℂ) R := .of_algebraMap_eq fun c => (w.commutes c).symm
  have : FaithfulSMul (MvPolynomial (Fin s) ℂ) R := (faithfulSMul_iff_algebraMap_injective _ _).2 w247127
  have : Algebra.IsIntegral (MvPolynomial (Fin s) ℂ) R := ⟨int h1 h3 sp w187560 w850106⟩
  have := w581521.w964983.v715206.w318652 (v894845 h1 h2 (MvPolynomial (Fin s) ℂ))
  exact Algebra.FiniteType.trans (S := MvPolynomial (Fin s) ℂ) inferInstance inferInstance
end w175273.G
