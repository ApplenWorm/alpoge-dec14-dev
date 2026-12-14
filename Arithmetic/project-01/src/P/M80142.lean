import P.M10272
import P.M47997
import P.M70172

namespace w123946

open MvPolynomial w242173.K Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type}
  [Fintype ι] {U : Set E} {g : E → ι → ℂ}

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
theorem w602877 {K : Set E} (hK : IsCompact K) (w130284 : ContinuousOn g K) (ne : ∀ k ∈ K, g k ≠ 0) :
    IsClosed (w539138 K g) := by
  obtain ⟨m, m0, hm⟩ := hK.exists_forall_le' w130284.norm (a := 0) fun k hk => norm_pos_iff.2 (ne k hk)
  refine isClosed_of_closure_subset fun v w573381 => ?_
  have cp : IsCompact ((fun w : ℂ × E => w.1 • g w.2) ''
      Metric.closedBall 0 ((‖v‖ + 1) / m) ×ˢ K) :=
    ((isCompact_closedBall _ _).prod hK).image_of_continuousOn
      (continuousOn_fst.smul (w130284.comp continuousOn_snd fun _ hw => hw.2))
  obtain ⟨w, hw, rfl⟩ := closure_minimal (t := (fun w : ℂ × E => w.1 • g w.2) ''
    Metric.closedBall 0 ((‖v‖ + 1) / m) ×ˢ K) (by
      rintro _ ⟨hz, k, hk, c, rfl⟩
      refine ⟨(c, k), ⟨?_, hk⟩, rfl⟩
      have := (norm_lt_of_mem_ball hz).le
      rw [norm_smul] at this
      rw [mem_closedBall_zero_iff, le_div_iff₀ m0]
      exact (mul_le_mul_of_nonneg_left (hm k hk) (norm_nonneg _)).trans this) cp.isClosed
    (Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self one_pos, w573381⟩)
  exact ⟨w.2, hw.2, w.1, rfl⟩

omit [FiniteDimensional ℂ E] in
theorem w814552 (h : Cone U g) (h₁ : w055914 U fun _ : Unit => g) {u₀ : E} (hu : u₀ ∈ U)
    {N : Set (ℂ × E)} (hN : N ∈ 𝓝 (1, u₀)) :
    ∀ᶠ z in 𝓝 (g u₀), z ∈ w539138 U g → ∃ w ∈ N, w.1 • g w.2 = z := by
  obtain ⟨K, hK, KU, hc⟩ := h.w115587
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne u₀ hu)
  have c1 : ContinuousAt (fun p : (ι → ℂ) × E => g p.2 i) (g u₀, u₀) :=
    (continuous_apply i).continuousAt.comp ((h.w464246 u₀ hu).continuousAt.comp_of_eq continuousAt_snd rfl)
  have c2 : ContinuousAt (fun p : (ι → ℂ) × E => (p.1 i / g p.2 i, p.2)) (g u₀, u₀) :=
    (((continuous_apply i).comp continuous_fst).continuousAt.div c1 hi).prodMk continuousAt_snd
  have e := (c1.eventually_ne hi).and (c2.eventually_mem (by rwa [div_self hi]))
  rw [nhds_prod_eq, eventually_prod_iff] at e
  obtain ⟨pa, a, pb, b, e⟩ := e
  let B := {k ∈ K | ¬ ∃ w, pb w ∧ ∃ c : ℂ, g k = c • g w}
  have w934579 : closure B ⊆ K := closure_minimal (fun _ h => h.1) hK.isClosed
  have cl := w602877 (hK.of_isClosed_subset isClosed_closure w934579)
    (h.w464246.continuousOn.mono (w934579.trans KU)) fun k hk => h.ne k (KU (w934579 hk))
  have n : g u₀ ∉ w539138 (closure B) g := by
    rintro ⟨k, hk, c, e⟩
    have c0 : c ≠ 0 := by
      rintro rfl
      exact h.ne u₀ hu (e.trans (zero_smul _ _))
    obtain ⟨w, w247127, w', w187560, w850106⟩ := ((mem_closure_iff_frequently.1 hk).and_eventually
      (h₁ u₀ hu k (KU (w934579 hk)) (fun _ => ⟨c⁻¹, (eq_inv_smul_iff₀ c0).2 e.symm⟩) _ b)).exists
    exact w247127.2 ⟨w', w187560, w850106 ()⟩
  filter_upwards [a, cl.isOpen_compl.mem_nhds n] with z w617143 w020316
  rintro ⟨u, hu, c, rfl⟩
  obtain ⟨k, hk, c', e₁⟩ := hc u hu
  rw [e₁, smul_smul] at w617143 w020316 ⊢
  obtain ⟨w, w247127, c'', e₂⟩ := not_not.1 fun d => w020316 ⟨k, subset_closure ⟨hk, d⟩, _, rfl⟩
  rw [e₂, smul_smul] at w617143 ⊢
  obtain ⟨w694113, w033666⟩ := e w617143 w247127
  exact ⟨_, w033666, by simp [mul_div_cancel_right₀ _ (show g w i ≠ 0 from w694113)]⟩

theorem w256867 {κ : Type} [Fintype κ] {Q : Polynomial (MvPolynomial κ ℂ)} (hQ : Q.Monic)
    {α : Type} {l : Filter α} {η : α → κ → ℂ} {t : α → ℂ} {p : (κ → ℂ) × ℂ}
    (h : Tendsto (fun a => (η a, t a)) l (𝓝 p)) {δ : ℝ} (hδ : 0 < δ)
    (h₁ : ∃ᶠ a in l, (Q.map (eval (η a))).Separable ∧ Q.eval₂ (eval (η a)) (t a) = 0 ∧
      ∀ r ≠ t a, Q.eval₂ (eval (η a)) r = 0 → δ ≤ ‖t a - r‖) :
    Q.derivative.eval₂ (eval p.1) p.2 ≠ 0 := by
  classical
  intro c
  have h2 := (((w058892 Q.derivative p).continuousAt.tendsto.comp h).norm).eventually_lt_const
    (u := δ ^ (Q.natDegree - 1)) (by rw [c, norm_zero]; positivity)
  obtain ⟨a, ⟨a1, a2, a3⟩, w560602⟩ := (h₁.and_eventually h2).exists
  have m := hQ.map (eval (η a))
  have sp := IsAlgClosed.splits (Q.map (eval (η a)))
  have r : t a ∈ (Q.map (eval (η a))).roots :=
    (Polynomial.mem_roots m.ne_zero).2 ((Polynomial.eval_map _ _).trans a2)
  rw [Function.comp_apply, ← Polynomial.eval_map, ← Polynomial.derivative_map,
    sp.eval_root_derivative m r, ← hQ.natDegree_map (eval (η a)), sp.natDegree_eq_card_roots,
    ← Nat.pred_eq_sub_one, ← Multiset.card_erase_of_mem r] at w560602
  refine absurd w560602 (not_lt.2 ?_)
  rw [← normHom_apply, map_multiset_prod, Multiset.map_map, ← Multiset.prod_replicate,
    ← Multiset.map_const']
  refine Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => hδ.le) fun x hx => ?_
  have := (Polynomial.nodup_roots a1).mem_erase_iff.1 hx
  exact a3 x this.1 ((Polynomial.eval_map _ _).symm.trans ((Polynomial.mem_roots m.ne_zero).1 this.2))

theorem w183520 (h : Cone U g) (h₁ : w055914 U fun _ : Unit => g) {u₀ : E} (hu : u₀ ∈ U) {κ : Type}
    [Fintype κ] (L : (ι → ℂ) →L[ℂ] κ → ℂ) {Γ : (ℂ × E) ≃L[ℂ] κ → ℂ}
    (w614768 : HasStrictFDerivAt (fun w : ℂ × E => L (w.1 • g w.2)) (Γ : ℂ × E →L[ℂ] _) (1, u₀))
    (k : MvPolynomial ι ℂ) {Q : ι → Polynomial (MvPolynomial κ ℂ)} (w413276 : ∀ i, (Q i).Monic)
    (w022064 : ∀ i, ∀ z ∈ w539138 U g, (Q i).eval₂ (eval (L z)) (z i) = 0)
    (t2 : ∀ z ∈ w539138 U g, L z = L (g u₀) → z ≠ g u₀ → eval z k ≠ eval (g u₀) k) :
    ∃ δ > 0, ∀ᶠ w : ℂ × E in 𝓝 (1, u₀), ∀ z ∈ w539138 U g, L z = L (w.1 • g w.2) →
      eval z k ≠ eval (w.1 • g w.2) k → δ ≤ ‖eval (w.1 • g w.2) k - eval z k‖ := by
  have := FiniteDimensional.complete ℂ E
  obtain ⟨W, w352017, w926680, w569026⟩ := eventually_nhds_iff.1 (w814552 h h₁ hu w614768.eventually_left_inverse)
  have w809109 := L.continuous
  have cp : IsCompact ((w539138 U g ∩ L ⁻¹' Metric.closedBall (L (g u₀)) 1) \ W) := by
    choose C hC using fun i => w949322 (w413276 i) (L (g u₀))
    exact ((isCompact_univ_pi fun i => isCompact_closedBall (0 : ℂ) (C i)).of_isClosed_subset
      ((w566942 h).inter (Metric.isClosed_closedBall.preimage w809109)) fun z hz i _ =>
        mem_closedBall_zero_iff.2 (hC i _ hz.2 _ (w022064 i z hz.1))).diff w926680
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1
    (cp.image (w809109.prodMk (MvPolynomial.continuous_eval k))).isClosed.isOpen_compl
    (L (g u₀), eval (g u₀) k) (by
      rintro ⟨z, hz, e⟩
      exact t2 z hz.1.1 (congrArg Prod.fst e) (fun c => hz.2 (c ▸ w569026)) (congrArg Prod.snd e))
  have w001921 : Tendsto (fun w : ℂ × E => w.1 • g w.2) (𝓝 (1, u₀)) (𝓝 (g u₀)) := by
    simpa using (w476233 h (w := (1, u₀)) hu).continuousAt.tendsto
  refine ⟨_, half_pos ε0, ?_⟩
  filter_upwards [w614768.eventually_left_inverse, ((w809109.tendsto _).comp w001921).eventually
    (Metric.ball_mem_nhds _ (lt_min ε0 one_pos)),
    (((MvPolynomial.continuous_eval k).tendsto _).comp w001921).eventually
      (Metric.ball_mem_nhds _ (half_pos ε0))] with w w850106 w392929 w705478 z w617143 w020316 hr
  have w574720 : z ∉ W := fun c => by
    obtain ⟨w', a1, a2⟩ := w352017 z c w617143
    have a3 : w614768.localInverse _ _ _ (L (w'.1 • g w'.2)) = w' := a1
    rw [a2, w020316, w850106] at a3
    exact hr (by rw [← a2, a3])
  by_contra c
  replace w392929 : dist (L (w.1 • g w.2)) (L (g u₀)) < min ε 1 := w392929
  rw [lt_min_iff, ← w020316] at w392929
  refine hε (a := (L z, eval z k)) ?_ ⟨z, ⟨⟨w617143, w392929.2.le⟩, w574720⟩, rfl⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  refine ⟨w392929.1, (dist_triangle_left _ _ (eval (w.1 • g w.2) k)).trans_lt ?_⟩
  rw [← add_halves ε]
  exact add_lt_add ((dist_eq_norm _ _).trans_lt (not_le.1 c)) w705478

set_option maxHeartbeats 600000 in
theorem w652702 (h : Cone U g) (h₁ : w055914 U fun _ : Unit => g) {u₀ : E} (hu : u₀ ∈ U) :
    ∃ (L : Matrix (Fin (Module.finrank ℂ E + 1)) ι ℂ) (k : MvPolynomial ι ℂ)
      (j : MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ →ₐ[ℂ] MvPolynomial ι ℂ)
      (P : Polynomial (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ)),
      (∀ η, ∃ (t : E) (c : ℂ), L.mulVec (fderiv ℂ g u₀ t + c • g u₀) = η) ∧
      (∀ i, j (X i) = ∑ l, C (L i l) * X l) ∧
      (∀ z ∈ w539138 U g, eval z (P.eval₂ j.toRingHom k) = 0) ∧
      eval (g u₀) (P.derivative.eval₂ j.toRingHom k) ≠ 0 ∧
      ∀ (a b : MvPolynomial ι ℂ) (Q : Polynomial (MvPolynomial ι ℂ)),
        (∃ z ∈ w539138 U g, eval z b ≠ 0) → Q.Monic →
        (∀ z ∈ w539138 U g, eval z ((Q.scaleRoots b).eval a) = 0) →
        ∃ G : Polynomial _, ∀ z ∈ w539138 U g,
          eval z (a * P.derivative.eval₂ j.toRingHom k - G.eval₂ j.toRingHom k * b) = 0 := by
  classical
  have := FiniteDimensional.complete ℂ E
  obtain ⟨L, L1, L2⟩ := w615601 h hu
  choose Q w413276 w565278 using L2
  let y : Fin (Module.finrank ℂ E + 1) → MvPolynomial ι ℂ := fun i => ∑ l, C (L i l) * X l
  have w445233 : ∀ z P, eval z (aeval y P) = eval (L.mulVec z) P := fun z P => by
    rw [w048603]
    simp [y]
    rfl
  have ey' : ∀ z (P : Polynomial _) k, eval z (P.eval₂ (aeval y).toRingHom k) =
      P.eval₂ (eval (L.mulVec z)) (eval z k) := fun z P k => by
    rw [Polynomial.hom_eval₂]
    exact congrArg (fun φ => P.eval₂ φ _) (RingHom.ext (w445233 z))
  let I : Ideal (MvPolynomial ι ℂ) :=
    { carrier := {P | ∀ z ∈ w539138 U g, eval z P = 0}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun a b z hz => by rw [map_add, a z hz, b z hz, add_zero]
      smul_mem' := fun _ _ a z hz => by rw [smul_eq_mul, map_mul, a z hz, mul_zero] }
  have hI : ∀ P, P ∈ I ↔ ∀ z ∈ w539138 U g, eval z P = 0 := fun _ => Iff.rfl
  have x0 : g u₀ ∈ w539138 U g := ⟨u₀, hu, 1, (one_smul _ _).symm⟩
  have : I.IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun c => by simpa using c _ x0, w379508 h⟩
  clear_value I
  let w859874 := LinearMap.toContinuousLinearMap L.mulVecLin
  have w020604 := w476233 h (w := (1, u₀)) hu
  have w506766 := ((hasFDerivAt_fst (𝕜 := ℂ) (p := ((1 : ℂ), u₀))).smul
    ((h.w464246 u₀ hu).differentiableAt.hasFDerivAt.comp ((1 : ℂ), u₀) hasFDerivAt_snd)).fderiv
  have w614768 := w859874.hasStrictFDerivAt.comp ((1 : ℂ), u₀) w020604.hasStrictFDerivAt
  have ap : ∀ w : ℂ × E, w859874.comp (fderiv ℂ (fun w : ℂ × E => w.1 • g w.2) (1, u₀)) w =
      L.mulVec (fderiv ℂ g u₀ w.2 + w.1 • g u₀) := fun w => by
    erw [w506766]
    simp [w859874, Matrix.mulVec_add, Matrix.mulVec_smul]
  generalize w859874.comp (fderiv ℂ (fun w : ℂ × E => w.1 • g w.2) (1, u₀)) = Γ at w614768 ap
  have inj : Function.Injective Γ.toLinearMap := (injective_iff_map_eq_zero _).2 fun w e =>
    Prod.ext (L1 _ _ ((ap w).symm.trans e)).2 (L1 _ _ ((ap w).symm.trans e)).1
  have sj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [add_comm])).1 inj
  let Γ' := (LinearEquiv.ofBijective _ ⟨inj, sj⟩).toContinuousLinearEquiv
  replace w614768 : HasStrictFDerivAt (fun w : ℂ × E => L.mulVec (w.1 • g w.2))
    (Γ' : ℂ × E →L[ℂ] _) (1, u₀) := w614768
  have w535036 : ∀ᶠ w : ℂ × E in 𝓝 (1, u₀), w.2 ∈ U :=
    continuousAt_snd.eventually (h.isOpen.mem_nhds hu)
  have fr : ∀ D : MvPolynomial _ ℂ, D ≠ 0 →
      ∃ᶠ w : ℂ × E in 𝓝 (1, u₀), eval (L.mulVec (w.1 • g w.2)) D ≠ 0 := fun D hD => by
    have := w228199 hD (L.mulVec ((1 : ℂ) • g u₀))
    rwa [← w614768.map_nhds_eq_of_equiv, frequently_map] at this
  obtain ⟨R, _, _, _, π, hπ, z0⟩ : ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra ℂ R)
      (π : MvPolynomial ι ℂ →ₐ[ℂ] R), Function.Surjective π ∧ ∀ P, π P = 0 ↔ P ∈ I :=
    ⟨_, _, inferInstance, _, Ideal.Quotient.mkₐ ℂ I, Ideal.Quotient.mkₐ_surjective ℂ I,
      fun P => Ideal.Quotient.eq_zero_iff_mem⟩
  let _ := (π.comp (aeval y)).toRingHom.toAlgebra
  have am : ∀ P : MvPolynomial _ ℂ, algebraMap _ R P = π (aeval y P) := fun _ => rfl
  have w855738 : ∀ (P : Polynomial (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ)) k,
      π (P.eval₂ (aeval y).toRingHom k) = Polynomial.aeval (π k) P := fun P k =>
    Polynomial.hom_eval₂ P _ π.toRingHom k
  have : FaithfulSMul (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ) R :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 ((injective_iff_map_eq_zero _).2 fun P hP => by
      by_contra c
      obtain ⟨w, w247127, w187560⟩ := ((fr P c).and_eventually w535036).exists
      exact w247127 (w445233 _ P ▸ (hI _).1 ((z0 _).1 hP) _ ⟨_, w187560, _, rfl⟩))
  have : IsScalarTower ℂ (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ) R :=
    .of_algHom (π.comp (aeval y))
  have : Algebra.IsIntegral (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ)
      R := ⟨fun x => by
    obtain ⟨x, rfl⟩ := hπ x
    induction x using MvPolynomial.induction_on with
    | C c =>
      rw [← algebraMap_eq, AlgHom.commutes, IsScalarTower.algebraMap_apply ℂ
        (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ)]
      exact isIntegral_algebraMap
    | add p q hp hq => exact map_add π p q ▸ hp.add hq
    | mul_X p i hp =>
      refine map_mul π p _ ▸ hp.mul ⟨Q i, w413276 i, (w855738 _ _).symm.trans ((z0 _).2 ((hI _).2 ?_))⟩
      rintro _ ⟨u, hu, c, rfl⟩
      rw [ey', eval_X]
      exact w565278 i u hu c⟩
  have := Algebra.FiniteType.of_surjective π hπ
  have := Algebra.FiniteType.of_restrictScalars_finiteType ℂ
    (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ) R
  have : Module.Finite (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ) R :=
    Algebra.IsIntegral.finite
  have w022064 : ∀ i, ∀ z ∈ w539138 U g, (Q i).eval₂ (eval (L.mulVec z)) (z i) = 0 := by
    rintro i _ ⟨u, hu, c, rfl⟩
    exact w565278 i u hu c
  have fin : {z ∈ w539138 U g | L.mulVec z = L.mulVec (g u₀) ∧ z ≠ g u₀}.Finite :=
    (Set.Finite.pi' fun i => (((Q i).map (eval (L.mulVec (g u₀)))).roots.toFinset).finite_toSet).subset
      fun z hz i => Multiset.mem_toFinset.2 ((Polynomial.mem_roots ((w413276 _).map _).ne_zero).2
        ((Polynomial.eval_map _ _).trans (hz.2.1 ▸ w022064 i z hz.1)))
  choose i hi using fun z : fin.toFinset => Function.ne_iff.1 (fin.mem_toFinset.1 z.2).2.2.symm
  obtain ⟨s, s1, s2⟩ : ∃ s : MvPolynomial ι ℂ, eval (g u₀) s ≠ 0 ∧ ∀ z : fin.toFinset, eval z s = 0 :=
    ⟨∏ z : fin.toFinset, (X (i z) - C (z.1 (i z))), by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun z _ => by simpa [sub_eq_zero] using hi z,
      fun z => by rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ z) (by simp)]⟩
  obtain ⟨p, hp⟩ := w974288 (A := MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ) (π s)
  obtain ⟨p, rfl⟩ := hπ p
  obtain ⟨t, ht⟩ := (hp.union (Set.finite_iUnion (ι := fin.toFinset)
    (f := fun z => {t : ℕ | eval z.1 (s + t * p) = eval (g u₀) (s + t * p)}) fun z =>
      Set.Subsingleton.finite fun a ha b hb => by
        simp only [Set.mem_ofPred_eq, map_add, map_mul, map_natCast, s2] at ha hb
        refine Nat.cast_injective (R := ℂ) (mul_left_cancel₀ s1 ?_)
        linear_combination (b : ℂ) * ha - (a : ℂ) * hb)).exists_notMem
  rw [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not, ← map_natCast π, ← map_mul, ← map_add,
    Set.mem_iUnion, not_exists] at ht
  obtain ⟨t1, t2⟩ := ht
  replace t2 : ∀ z : fin.toFinset, eval z.1 (s + t * p) ≠ eval (g u₀) (s + t * p) := t2
  generalize s + t * p = k at t1 t2
  have int := Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ) (π k)
  have P0 : ∀ z ∈ w539138 U g, eval z ((minpoly
      (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ) (π k)).eval₂ (aeval y).toRingHom k) = 0 :=
    (hI _).1 ((z0 _).1 ((w855738 _ _).trans (minpoly.aeval _ _)))
  refine ⟨L, k, aeval y, minpoly _ (π k), fun η => ?_, aeval_X y, P0, ?_, fun a b Q' hb hQ' e => ?_⟩
  · obtain ⟨w, hw⟩ := sj η
    exact ⟨w.2, w.1, (ap w).symm.trans hw⟩
  swap
  · obtain ⟨G, hG⟩ := t1 (π a) (π b) (Q'.map π.toRingHom)
      (fun c => hb.elim fun z hz => hz.2 ((hI _).1 ((z0 _).1 c) z hz.1)) (hQ'.map _) (by
        have := Polynomial.map_scaleRoots Q' b π.toRingHom (by simp [hQ'.leadingCoeff])
        refine (congrArg _ this.symm).trans ((Polynomial.eval_map_apply _ a).trans ?_)
        exact (z0 _).2 ((hI _).2 e))
    refine ⟨G, (hI _).1 ((z0 _).1 ?_)⟩
    rw [map_sub, map_mul, map_mul, w855738, w855738, ← hG, mul_comm, sub_self]
  obtain ⟨D, w109557, sp⟩ := w561499 (minpoly.monic int) (minpoly.irreducible int)
  obtain ⟨δ, δ0, hδ⟩ := w183520 h h₁ hu w859874 w614768 k w413276 w022064 fun z w617143 w020316 w209388 =>
    t2 ⟨z, fin.mem_toFinset.2 ⟨w617143, w020316, w209388⟩⟩
  have w001921 : Tendsto (fun w : ℂ × E => w.1 • g w.2) (𝓝 (1, u₀)) (𝓝 (g u₀)) := by
    simpa using w020604.continuousAt.tendsto
  rw [ey']
  refine w256867 (η := fun w : ℂ × E => L.mulVec (w.1 • g w.2))
    (t := fun w => eval (w.1 • g w.2) k) (p := (L.mulVec (g u₀), eval (g u₀) k)) (minpoly.monic int)
    (((w859874.continuous.tendsto _).comp w001921).prodMk_nhds
      (((MvPolynomial.continuous_eval k).tendsto _).comp w001921)) δ0
    (((fr D w109557).and_eventually (w535036.and hδ)).mono ?_)
  rintro w ⟨w247127, w187560, w850106⟩
  refine ⟨sp _ w247127, (ey' _ _ _).symm.trans (P0 _ ⟨_, w187560, _, rfl⟩), fun r hr e => ?_⟩
  obtain ⟨ψ, h1, h2⟩ := w765926 _ _ e
  have e' : ∀ P, eval (fun i => ψ (π (X i))) P = ψ (π P) := fun P => DFunLike.congr_fun
    (ringHom_ext (f := eval fun i => ψ (π (X i))) (g := ψ.comp π.toRingHom) (fun c => by
      have := h1 (C c)
      rw [am, aeval_C, eval_C] at this
      exact (eval_C c).trans this.symm) fun i => by simp) P
  generalize (fun i => ψ (π (X i))) = z at e'
  have w617143 : z ∈ w539138 U g := by
    by_cases c : z = 0
    · exact ⟨u₀, hu, 0, c.trans (zero_smul _ _).symm⟩
    · exact h.w407061 c fun P hP => (e' P).trans (by
        rw [(z0 P).2 ((hI P).2 (by rintro _ ⟨u, hu, c, rfl⟩; exact hP u hu c)), map_zero])
  have w020316 : L.mulVec z = L.mulVec (w.1 • g w.2) := _root_.funext fun i => by
    have := (w445233 z (X i)).symm.trans ((e' _).trans (h1 (X i)))
    rwa [eval_X, eval_X] at this
  obtain rfl : eval z k = r := (e' k).trans h2
  exact w850106 z w617143 w020316 hr

theorem w782770 (h : Cone U g) (h₁ : w055914 U fun _ : Unit => g) {u₀ : E} (hu : u₀ ∈ U)
    {a b : MvPolynomial ι ℂ} (hb : ∃ u ∈ U, ∃ c : ℂ, eval (c • g u) b ≠ 0)
    {Q : Polynomial (MvPolynomial ι ℂ)} (hQ : Q.Monic)
    (h₂ : ∀ u ∈ U, ∀ c : ℂ, eval (c • g u) b ≠ 0 →
      Q.eval₂ (eval (c • g u)) (eval (c • g u) a / eval (c • g u) b) = 0) :
    ∃ a' b' : MvPolynomial ι ℂ, eval (g u₀) b' ≠ 0 ∧
      ∀ u ∈ U, ∀ c : ℂ, eval (c • g u) (a * b' - a' * b) = 0 := by
  obtain ⟨L, k, j, P, -, -, -, h3, h4⟩ := w652702 h h₁ hu
  obtain ⟨u, hu', c, hc⟩ := hb
  obtain ⟨G, hG⟩ := h4 a b Q ⟨_, ⟨u, hu', c, rfl⟩, hc⟩ hQ ((w379508 h (P := b) (by
    rintro _ ⟨u, hu, c, rfl⟩
    rw [map_mul]
    by_cases d : eval (c • g u) b = 0
    · rw [d, zero_mul]
    · have := Polynomial.scaleRoots_eval₂_mul (p := Q) (eval (c • g u))
        (eval (c • g u) a / eval (c • g u) b) b
      rw [mul_div_cancel₀ _ d, Polynomial.eval₂_at_apply, h₂ u hu c d, mul_zero] at this
      rw [this, mul_zero])).resolve_left fun d => hc (d _ ⟨u, hu', c, rfl⟩))
  exact ⟨_, _, h3, fun u hu c => hG _ ⟨u, hu, c, rfl⟩⟩

end w123946
