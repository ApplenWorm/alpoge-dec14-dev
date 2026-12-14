import P.M42736
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.W
open MvPolynomial IntermediateField E291425 w901613.w546555
open w955610 (v343061 v159054 w001567)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]
variable {x : Fin 3 → Ω} {f : v838904 κ 2} {q : w704041 Ω 2} {u : Ω} {φ : Ω →ₐ[κ] Ω}

theorem w440814 {M : Type} [Field M] (j : M →+* Ω) (n : ℕ) (P : w704041 M 2) :
    homogeneousComponent n (MvPolynomial.map j P) = MvPolynomial.map j (homogeneousComponent n P) :=
  MvPolynomial.ext _ _ fun α => by simp [coeff_homogeneousComponent, coeff_map, apply_ite j]
theorem w621063 {s : Set Ω} {t : Ω} (ht : t ∉ v510590 κ s) {y : Fin 3 → Ω} (hy : ∀ i, y i ∈ s) (P : w704041 (adjoin κ s) 2)
    (h : aeval (t • y) P = 0) (n : ℕ) : eval y (homogeneousComponent n (MvPolynomial.map (algebraMap _ Ω) P)) = 0 := by
  rw [w440814]
  exact (map_eval (algebraMap (adjoin κ s) Ω) (fun i => ⟨y i, subset_adjoin _ _ (hy i)⟩) _).symm.trans
    ((congrArg _ (v975481 (mt w571802.2 ht) (fun i => ⟨y i, subset_adjoin _ _ (hy i)⟩) P h n)).trans (map_zero _))
theorem w551701.v777704 (h : w551701 κ x) {t : Ω} (ht : t ∉ v510590 κ (Set.range x)) : AlgebraicIndependent κ (t • x) :=
  algebraicIndependent_iff.2 fun P e => P.sum_homogeneousComponent.symm.trans (Finset.sum_eq_zero fun n _ => by_contra fun c =>
    h _ (w042895.w647353 (homogeneousComponent_isHomogeneous n P) c).1 (by
      have := w621063 ht (fun i => ⟨i, rfl⟩) (MvPolynomial.map (algebraMap κ _) P) ((aeval_map_algebraMap _ _ _).trans e) n
      rwa [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq, w440814, eval_map] at this))
variable [IsAlgClosed κ] [CharZero κ] [IsAlgClosed Ω]
theorem w381485 (h : v568754 f x φ u) : ∃ q, w103826 f x φ q u := by
  have w605533 := w551701.w671779 h.lift.ind
  obtain ⟨A, a1, a2⟩ : ∃ A : w704041 κ⟮u⟯ 2, w042895 A ∧ aeval x A = 0 := by
    by_contra! c
    have n := w605533.v164908 0
    have up : ∀ a b : Ω, a ∈ v510590 κ {b, u} → a ∈ v510590 κ⟮u⟯ {b} := fun a b e => by
      rw [w571802, Set.pair_comm, ← adjoin_simple_adjoin_simple] at e
      exact w571802.2 e
    have m := w799273 (w452341 n) (w571802.2 h.alg)
    by_cases k : x 1 / x 0 ∈ v510590 κ {u}
    · exact w551701.w042234 c (x 2 / x 0) ((w452341 n).trans (w799273 (Set.pair_subset
        (up _ _ (w799273 (Set.singleton_subset_iff.2 (w509514 _ (.inr rfl))) k)) (w509514 _ rfl))))
    · exact w551701.w042234 c (x 1 / x 0) ((w452341 n).trans (w799273 (Set.pair_subset (w509514 _ rfl) (up _ _ (v224196 (mt w654703.1 h.w568142) k
        (Set.insert_subset (w509514 _ (.inr rfl)) (Set.pair_subset (w509514 _ (.inl rfl)) m)))))))
  have w427552 := (w096168 (algebraMap _ Ω) a1).1
  obtain ⟨q, w087246, w105579, w358612⟩ := w258876 x _ w427552.1 ((aeval_map_algebraMap Ω x A).trans a2)
  have w733864 := w427552.v873494 w105579
  have one : v325187 q ⊆ v510590 κ {u} := (v236714 w427552.1 fun σ _ k => (_root_.map_dvd (v182749 σ) w105579).trans (dvd_of_eq (by
    rw [MvPolynomial.map_map]
    exact congrArg (MvPolynomial.map · A) (RingHom.ext fun a => k _ (w365601 a.2))))).trans (w799273 subset_rfl)
  have w548667 := (w096168 (φ : Ω →+* Ω) w733864).1
  have ap : φ ∘ x = f.v987712 x := funext h.lift.app
  exact ⟨q, h.lift.ind, ap, w415293 h.lift, w087246, w733864, w358612, one, fun c _ => w571802.2 (h.lift.alg c),
    w377413 w087246 w733864 ((w910061 Ω f).w047498 w548667).1 (w299628 w733864.1 one) ((w299628 w548667.1 (by
      rintro _ ⟨α, β, rfl⟩
      exact w931455 φ q α β ▸ w799273 (Set.singleton_subset_iff.2 (w571802.2 h.keep)) (w426285 φ (one ⟨α, β, rfl⟩)))).up f) w358612
      ((w051246 f x _).trans (by rw [← ap, w037886, show eval x q = 0 from w358612, map_zero])) fun k => w605533.w042234 u (k.trans (w799273 subset_rfl))⟩

omit [IsAlgClosed κ] in
theorem w908379 (w : w103826 f x φ q u) (hu : u ∈ v510590 κ (v343061 x)) (w753228 : Transcendental κ u) (y : Fin 3 → κ) :
    Base x u y ↔ eval (algebraMap κ Ω ∘ y) q = 0 := by
  have w605533 := w551701.w671779 w.ind
  refine ⟨fun h => by_contra fun n => ?_, fun h P e => ?_⟩
  · obtain ⟨O, w802905, w538570, w179563⟩ := w955610.D.w219048 (k := κ) (fun o : Option (Fin 3) => o.elim u x)
      (P := w001567 κ fun o : Option (Fin 3) => o.elim u fun i => algebraMap κ Ω (y i)) (RingHom.ker_isPrime _) h
    have ev : ∀ (z : Option (Fin 3) → Ω) (p : Polynomial κ), aeval z (Polynomial.aeval (X none) p) = Polynomial.aeval (z none) p :=
      fun z p => by rw [← Polynomial.aeval_algHom_apply, aeval_X]
    have m1 : ∀ a ∈ κ⟮u⟯, a ∈ O := fun a ha => by
      obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff κ a).1 ha
      have i : Polynomial.aeval u r ∈ O := by
        rw [Polynomial.aeval_eq_sum_range]
        exact sum_mem fun i _ => Algebra.smul_def (r.coeff i) (u ^ i) ▸ mul_mem (w802905 _) (pow_mem (w538570 none) i)
      by_cases z : Polynomial.aeval u s = 0
      · rw [z, div_zero]; exact zero_mem _
      have := not_lt.1 (mt (w179563 (Polynomial.aeval (X none) s)).2 fun c => z ((ev _ s).symm.trans c))
      rw [ev] at this
      exact div_eq_mul_inv (Polynomial.aeval u r) _ ▸ mul_mem i ((O.valuation_le_one_iff _).1 (by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ this))
    have w066881 : ∀ a, IsAlgebraic κ⟮u⟯ a → a ∈ O := fun a ha =>
      (w955610.D.w466619 κ⟮u⟯.toSubalgebra a).1 ha.isIntegral O m1
    obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 w.form.1
    have e : ∀ z, eval z q / q.coeff β = ∑ α ∈ q.support, q.coeff α / q.coeff β * ∏ i, z i ^ α i := fun z => by
      rw [eval_eq', Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => mul_div_right_comm _ _ _
    have a1 : IsAlgebraic κ⟮u⟯ (eval (algebraMap κ Ω ∘ y) q / q.coeff β) := by
      rw [e]
      exact (algebraicClosure κ⟮u⟯ Ω).sum_mem (fun α _ => mul_mem (w571802.1 (w.one ⟨α, β, rfl⟩)).isIntegral (prod_mem fun i _ =>
        pow_mem (isIntegral_algebraMap (x := algebraMap κ κ⟮u⟯ (y i))) _)) |>.isAlgebraic
    have a2 : O.valuation (eval (algebraMap κ Ω ∘ y) q / q.coeff β - eval x q / q.coeff β) < 1 := by
      rw [e, e, ← Finset.sum_sub_distrib]
      refine O.valuation.map_sum_lt one_ne_zero fun α _ => ?_
      rw [← mul_sub, map_mul]
      refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (w066881 _ (w571802.1 (w.one ⟨α, β, rfl⟩))))).trans_lt ?_
      have k := (w179563 (C (∏ i, y i ^ α i) - ∏ i, X (some i) ^ α i)).1 (by simp [w001567, RingHom.mem_ker])
      simp only [map_sub, map_prod, map_pow, aeval_C, aeval_X] at k
      exact k
    rw [w.on, zero_div, sub_zero] at a2
    have a3 := (O.valuation_le_one_iff _).2 (w066881 _ a1.inv)
    rw [map_inv₀] at a3
    exact a2.not_ge ((inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 (div_ne_zero n hβ)))).1 a3)
  obtain ⟨S, hS⟩ : ∃ S : ∀ (M : Type) [Field M] [Algebra κ M], M → w704041 M 2, ∀ (M : Type) [Field M] [Algebra κ M] (a : M),
    S M a = aeval (fun o : Option (Fin 3) => o.elim (C a) X) P := ⟨_, fun _ _ _ _ => rfl⟩
  have s1 : ∀ (M : Type) [Field M] [Algebra κ M] (j : M →ₐ[κ] Ω) a, MvPolynomial.map (j : M →+* Ω) (S M a) = S Ω (j a) :=
    fun M _ _ j a => by
      rw [hS, hS]
      exact (comp_aeval_apply _ (mapAlgHom j) P).trans (congrArg (aeval · P) (funext fun o => by cases o <;> simp))
  have s2 : ∀ z, eval z (S Ω u) = aeval (fun o : Option (Fin 3) => o.elim u z) P := fun z => by
    rw [hS]
    exact (comp_aeval_apply _ ((aeval z).restrictScalars κ) P).trans (congrArg (aeval · P) (funext fun o => by cases o <;> simp))
  have w624511 := s1 _ (adjoin κ (insert u (v343061 x))).val ⟨u, subset_adjoin _ _ (.inl rfl)⟩
  have n := w605533.v164908 0
  have w886459 := w621063 (s := insert u (v343061 x)) (fun k => w173230 w.ind (w799273 (Set.insert_subset hu (w509514 _)) k)) (y := (x 0)⁻¹ • x)
    (fun i => .inr ⟨i, 0, (div_eq_inv_mul _ _).symm⟩) (S _ ⟨u, subset_adjoin _ _ (.inl rfl)⟩) (by
      rw [smul_inv_smul₀ n, aeval_def, ← eval_map]; exact (congrArg _ w624511).trans ((s2 x).trans e))
  refine (s2 _).symm.trans ?_
  rw [← (S Ω u).sum_homogeneousComponent, map_sum]
  refine Finset.sum_eq_zero fun m _ => by_contra fun c => c (v138830 (w377413 (s := v510590 κ {u}) w.prime w.form (w042895.w647353
    (homogeneousComponent_isHomogeneous m _) fun z => c (by rw [z, map_zero])).1 (w299628 w.form.1 w.one)
    (fun σ k => ⟨1, one_ne_zero, by rw [← w440814, s1, k u (w509514 _ rfl), map_one, one_mul]⟩)
    ((w399216 w.form.2 _ _).trans (mul_eq_zero_of_right _ w.on)) ((congrArg (fun G => eval _ (homogeneousComponent m G)) w624511).symm.trans (w886459 m))
    fun k => (w605533.smul (inv_ne_zero n)).w042234 u (k.trans (w799273 subset_rfl))) h)

theorem w211703 : w033876 := fun w292559 _ _ _ _ _ _ _ _ _ _ _ _ _ _ h y e => (w381485 h).elim fun _ w =>
  (w908379 w (w571802.2 h.alg) h.w568142 y).2 (w.v037707 w292559 y ((w908379 w (w571802.2 h.alg) h.w568142 _).1 e))
theorem w432128 : w657582 := fun w292559 den _ _ _ _ _ _ _ _ _ _ d _ _ _ _ l h => (w381485 h).elim fun _ w => w.v896483 w292559 den d l

theorem w553079 (w292559 : w811773) (den : w885523.w277387) (d2 : 2 ≤ f.d) {b : ℕ} (w641148 : ∀ s : Set Ω, s.Finite → ∃ t, t ∉ v510590 κ s) (m : v251885 f b q)
    (c : ¬ v325187 q ⊆ v510590 κ ∅) : w329431 f := by
  obtain ⟨t, ht⟩ := w641148 _ (w208131 q)
  obtain ⟨y, w223984, y2⟩ := v532100 m.1 m.2.1 ht
  obtain ⟨s, hs⟩ := w641148 _ (Set.finite_range y)
  have ind := (w229559 m.1 m.2.1 c w223984 y2).v777704 hs
  have e : eval (s • y) q = 0 := (w399216 m.2.1.2 _ _).trans (mul_eq_zero_of_right _ w223984)
  generalize s • y = x at ind e
  obtain ⟨σ, hσ⟩ := w955610.D.v905798 (k := κ) (y := x) (y' := f.v987712 x) (Ideal.ext fun P => by
    simp only [w001567, RingHom.mem_ker, ← f.w506261, map_eq_zero_iff _ ind, map_eq_zero_iff _ f.w338841])
  obtain ⟨l, w702372, hl⟩ := w358749 w292559 d2 b ind (φ := σ.toAlgHom) hσ σ.bijective
  obtain ⟨u, -, -, hu⟩ := w770721 d2 ind m e
  refine w103826.v896483 w292559 den d2 w702372 ⟨ind, ?_, w859426 σ.bijective l, m.1, m.2.1, e, hu, (w025573 d2 (.w671779 ind) m e).trans (w799273 ?_), hl q m e⟩
  · rw [v838904.w529610]
    clear hl w702372
    induction l with
    | zero => rfl
    | succ l ih => rw [Function.iterate_succ_apply', ← ih, ← w169061, ← hσ, pow_succ]; rfl
  · rintro _ ⟨i, j, rfl⟩
    exact w365601 (div_mem (subset_adjoin _ _ ⟨i, rfl⟩) (subset_adjoin _ _ ⟨j, rfl⟩))

omit [IsAlgClosed κ] [CharZero κ] in
theorem w773357 : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra κ Ω) (j : (ℕ → κ) →ₐ[κ] Ω),
    (∀ a, j a = 0 → ∀ᶠ k in (Filter.hyperfilter ℕ : Filter ℕ), a k = 0) ∧ ∀ s : Set Ω, s.Finite → ∃ t, t ∉ v510590 κ s := by
  let F := Filter.Germ (Filter.hyperfilter ℕ : Filter ℕ) κ
  let Ω := AlgebraicClosure (FractionRing (MvPolynomial ℕ F))
  let j := (algebraMap F Ω).comp (Filter.Germ.coeRingHom (Filter.hyperfilter ℕ : Filter ℕ))
  letI : Algebra κ Ω := (j.comp (algebraMap κ (ℕ → κ))).toAlgebra
  refine ⟨Ω, _, inferInstance, _, ⟨j, fun _ => rfl⟩, fun a h => Filter.Germ.coe_eq.1 ((map_eq_zero (algebraMap F Ω)).1 h),
    fun s hs => by_contra fun c => ?_⟩
  have inj : Function.Injective (algebraMap (MvPolynomial ℕ F) Ω) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial ℕ F) (FractionRing (MvPolynomial ℕ F)) Ω]
    exact (algebraMap (FractionRing (MvPolynomial ℕ F)) Ω).injective.comp (IsFractionRing.injective (MvPolynomial ℕ F) _)
  have ind : AlgebraicIndependent κ fun n : ℕ => algebraMap (MvPolynomial ℕ F) Ω (X n) := algebraicIndependent_iff.2 fun P e =>
    MvPolynomial.map_injective ((Filter.Germ.coeRingHom (Filter.hyperfilter ℕ : Filter ℕ)).comp (algebraMap κ (ℕ → κ))) (RingHom.injective _)
      (inj (by
        rw [map_zero, map_zero, ← e]
        clear e
        induction P using MvPolynomial.induction_on with
        | C a => rw [map_C, aeval_C]; exact (IsScalarTower.algebraMap_apply F (MvPolynomial ℕ F) Ω _).symm
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p i hp => simp only [map_mul, hp, map_X, aeval_X]))
  exact Set.infinite_range_of_injective ind.injective (hs.finite_of_encard_le ((Matroid.Indep.encard_le_eRk_of_subset
    (M := AlgebraicIndependent.matroid κ Ω) ind.to_subtype_range fun t _ => not_not.1 (not_exists.1 c t)).trans
    ((Matroid.eRk_closure_eq _ _).trans_le (Matroid.eRk_le_encard _ _))))
omit [IsAlgClosed κ] [CharZero κ] in
theorem v519385 {m : ℕ} (p : ℕ → w704041 κ 2) (h : ∀ k, (p k).IsHomogeneous m) :
    ∃ P : w704041 (ℕ → κ) 2, P.IsHomogeneous m ∧ ∀ α k, P.coeff α k = (p k).coeff α := by
  classical
  have d : ∀ α : Fin 3 →₀ ℕ, α ∈ Finset.finsuppAntidiag Finset.univ m ↔ α.degree = m := fun α => by simp [Finsupp.degree_eq_sum]
  refine ⟨∑ α ∈ Finset.finsuppAntidiag Finset.univ m, monomial α fun k => (p k).coeff α,
    .sum _ _ _ fun α a => isHomogeneous_monomial _ ((d α).1 a), fun α k => ?_⟩
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', d]
  split_ifs with e
  exacts [rfl, ((h k).coeff_eq_zero e).symm]

theorem v509008 (w292559 : w811773) (den : w885523.w277387) : w626104 := by
  intro κ _ _ _ f d2 b E m
  obtain ⟨Ω, _, _, _, j, w271445, w641148⟩ := w773357 (κ := κ)
  have us : ∀ (g : v838904 κ 2) r, up κ g r = g.pull r := fun g r => congrArg (bind₁ · r) (funext fun i => MvPolynomial.map_id _)
  choose P p1 p2 w042049 using fun n => (w292559.1 κ 2 (f.pow n)).1 E m.1
  have dg : ∀ n, (P n).totalDegree ≤ b := fun n => (m.2.2 n).elim fun r h =>
    (totalDegree_le_of_dvd_of_isDomain ((w042049 n r).1 (us _ r ▸ h.2.2)) h.1.1).trans h.2.1
  obtain ⟨e, he⟩ := Finite.exists_infinite_fiber fun n => (⟨_, Nat.lt_succ_of_le (dg n)⟩ : Fin (b + 1))
  obtain ⟨i, w674330, w399631⟩ : ∃ i : ℕ → ℕ, i.Injective ∧ ∀ k, (P (i k)).totalDegree = e := ⟨fun k => (@Infinite.natEmbedding _ he k).1,
    Subtype.val_injective.comp (@Infinite.natEmbedding _ he).injective, fun k => congrArg Fin.val (@Infinite.natEmbedding _ he k).2⟩
  have nz : ∀ {n : ℕ} {p : ℕ → w704041 κ 2} {Q : w704041 (ℕ → κ) 2}, (∀ k, p k ≠ 0) → Q.IsHomogeneous n → (∀ α k, Q.coeff α k = (p k).coeff α) →
      w042895 (MvPolynomial.map (j : _ →+* Ω) Q) ∧ (MvPolynomial.map (j : _ →+* Ω) Q).totalDegree = n := fun {n p Q} a c d =>
    w042895.w647353 (c.map _) fun z => by
      obtain ⟨k, hk⟩ := ((Filter.eventually_all_finset Q.support).2 fun α _ =>
        w271445 (Q.coeff α) ((coeff_map _ _ _).symm.trans (congrArg (·.coeff α) z))).exists
      exact a k (MvPolynomial.ext _ _ fun α => (d α k).symm.trans ((em _).elim (hk α) fun c => congrFun (notMem_support_iff.1 c) k))
  obtain ⟨Q, w087246, w105579⟩ := v519385 (fun k => P (i k)) fun k => w399631 k ▸ (p2 _ m.2.1).2
  have w268104 := (nz (fun k => (p1 _).ne_zero) w087246 w105579).1
  have w269440 : ∀ s, ∃ r, w042895 r ∧ r.totalDegree ≤ b ∧ MvPolynomial.map (j : _ →+* Ω) Q ∣ up Ω (f.pow s) r := fun s => by
    have h1 : ∀ k, (P (i k + s) * X 0 ^ (b - (P (i k + s)).totalDegree)).IsHomogeneous b := fun k => by
      simpa only [Nat.add_sub_cancel' (dg _)] using (p2 (i k + s) m.2.1).2.mul (isHomogeneous_X_pow 0 (b - (P (i k + s)).totalDegree))
    have h2 := fun k => mul_ne_zero (p1 (i k + s)).ne_zero (pow_ne_zero (b - (P (i k + s)).totalDegree) (X_ne_zero 0))
    choose c hc using fun k => (w042049 (i k) ((f.pow s).pull (P (i k + s) * X 0 ^ (b - (P (i k + s)).totalDegree)))).1 (by
      rw [← v838904.w603443, ← v838904.v655958]; exact (w042049 _ _).2 (dvd_mul_right _ _))
    obtain ⟨R, r1, r2⟩ := v519385 _ h1
    obtain ⟨D, -, d1⟩ := v519385 (m := (f.pow s).d * b - e) c fun k => by
      obtain ⟨a, a'⟩ := w042895.w647353 (h1 k) (h2 k)
      obtain ⟨g, g'⟩ := (f.pow s).w047498 a
      have g1 := g.v873494 (Dvd.intro_left _ (hc k).symm)
      rw [hc, a', totalDegree_mul_of_isDomain (p1 _).ne_zero g1.1, w399631] at g'
      exact (Nat.eq_sub_of_add_eq' g') ▸ g1.2
    refine ⟨_, (nz h2 r1 r2).1, (nz h2 r1 r2).2.le, MvPolynomial.map (j : _ →+* Ω) D, ?_⟩
    have k : ∀ {p : ℕ → w704041 κ 2} {Q : w704041 (ℕ → κ) 2}, (∀ α k, Q.coeff α k = (p k).coeff α) → ∀ k,
        MvPolynomial.map (Pi.evalRingHom (fun _ => κ) k) Q = p k := fun h k => MvPolynomial.ext _ _ fun α => (coeff_map _ _ _).trans (h α k)
    rw [← map_mul, show Q * D = bind₁ (fun l => MvPolynomial.map (algebraMap κ _) ((f.pow s).F l)) R from
      MvPolynomial.ext _ _ fun α => funext fun n => (coeff_map (Pi.evalRingHom (fun _ => κ) n) _ α).symm.trans (.trans (by
        rw [map_mul, k w105579, k d1, ← hc, map_bind₁, k r2, ← us]
        simp only [MvPolynomial.map_map]; rfl) (coeff_map (Pi.evalRingHom (fun _ => κ) n) _ α)), map_bind₁]
    simp only [up, MvPolynomial.map_map, AlgHom.comp_algebraMap]
  refine or_iff_not_imp_right.2 fun nm => ?_
  have ind : ∀ G : w704041 Ω 2, G ∣ MvPolynomial.map (j : _ →+* Ω) Q → ∃ A : w704041 κ 2,
      Associated (MvPolynomial.map (algebraMap κ Ω) A) G := fun G => by
    induction G using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact fun _ => ⟨0, by rw [map_zero]⟩
    | h₂ G h => exact fun _ => ⟨1, map_one (MvPolynomial.map (algebraMap κ Ω)) ▸ (associated_one_iff_isUnit.2 h).symm⟩
    | h₃ G p _ hp ih =>
      intro d
      have d' := (dvd_mul_right p G).trans d
      obtain ⟨A, -, a⟩ := const (κ := κ) (w268104.v873494 d') (not_not.1 (mt (w553079 w292559 den d2 w641148 ⟨hp, w268104.v873494 d', fun s =>
        (w269440 s).imp fun _ h => ⟨h.1, h.2.1, d'.trans h.2.2⟩⟩) nm))
      obtain ⟨A', a'⟩ := ih ((dvd_mul_left G p).trans d)
      exact ⟨A * A', map_mul (MvPolynomial.map (algebraMap κ Ω)) A A' ▸ a.mul_mul a'⟩
  obtain ⟨A, v, w573381⟩ := ind _ dvd_rfl
  obtain ⟨c, -, hc⟩ := isUnit_iff_eq_C_of_isReduced.1 v.isUnit
  have w160042 : A ≠ 0 := fun z => w268104.1 (by rw [← w573381, z, map_zero, zero_mul])
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 w160042
  have co : ∀ α, j (Q.coeff α) = c * algebraMap κ Ω (A.coeff α) := fun α => by
    rw [← coeff_map, ← coeff_C_mul, ← hc, mul_comm, w573381, coeff_map]; rfl
  have ev : ∀ᶠ k in (Filter.hyperfilter ℕ : Filter ℕ), ∀ α, A.coeff β * Q.coeff α k = Q.coeff β k * A.coeff α := by
    classical
    refine ((Filter.eventually_all_finset (Q.support ∪ A.support)).2 fun α _ => w271445 (A.coeff β • Q.coeff α - A.coeff α • Q.coeff β)
      (by rw [map_sub, map_smul, map_smul, co, co, Algebra.smul_def, Algebra.smul_def]; ring)).mono fun k h α => ?_
    by_cases e : α ∈ Q.support ∪ A.support
    · exact (sub_eq_zero.1 (h α e)).trans (mul_comm _ _)
    · simp only [Finset.mem_union, not_or, notMem_support_iff] at e
      simp [e.1, e.2]
  refine w043498 w292559 m.1 m.2.1 w160042 (Set.Infinite.image w674330.injOn fun c => Filter.notMem_hyperfilter_of_finite c ev) ?_
  rintro _ ⟨k, hk, rfl⟩
  have e1 : P (i k) * C (A.coeff β) = C ((P (i k)).coeff β) * A := MvPolynomial.ext _ _ fun α => by
    rw [mul_comm, coeff_C_mul, coeff_C_mul, ← w105579, ← w105579]; exact hk α
  exact (w042049 _ _).2 (((p1 _).dvd_or_dvd (Dvd.intro _ e1)).resolve_left fun d => (p1 _).not_unit (isUnit_of_dvd_unit d (IsUnit.map C
    (Ne.isUnit fun z => mul_ne_zero (p1 _).ne_zero (C_ne_zero.2 hβ) (by rw [e1, z, map_zero, zero_mul])))))

end
end w901613.W
