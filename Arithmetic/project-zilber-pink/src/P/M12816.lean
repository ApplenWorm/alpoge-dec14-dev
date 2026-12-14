import P.M83617

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w581521.v568754
open Matrix Complex Set Filter Topology w174642.B w174642.w370419
open w581521.w964983 (v930430 w488775)
open MvPolynomial Metric
variable {D : w063846}

theorem w615984 {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (s : ℂ) (x : σ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : d.degree = k := by_contra fun h => (mem_support_iff.1 hd) (hP.coeff_eq_zero h)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← Finsupp.degree_eq_sum, this]
  ring
theorem w465756 {A ι : Type} [CommRing A] [Algebra ℂ A] (f : ι → A) (i : ι) :
    IsIntegral (Algebra.adjoin ℂ (range f)) (f i) :=
  isIntegral_algebraMap (R := Algebra.adjoin ℂ (range f)) (x := ⟨f i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)
theorem w110703 {A ι : Type} [CommRing A] [Algebra ℂ A] (x : ι → A) (a : A) (P : Polynomial (MvPolynomial ι ℂ)) (m : P.Monic)
    (h : P.eval₂ (aeval (R := ℂ) x).toRingHom a = 0) : IsIntegral (Algebra.adjoin ℂ (range x)) a := by
  let φ := aeval (R := ℂ) fun i => (⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin ℂ (range x))
  refine ⟨P.map φ.toRingHom, m.map _, ?_⟩
  rw [Polynomial.eval₂_map, ← h]
  congr 1
  exact ringHom_ext (fun c => (congrArg Subtype.val (aeval_C _ c)).trans (aeval_C x c).symm)
    fun i => (congrArg Subtype.val (aeval_X _ i)).trans (aeval_X x i).symm
theorem w030184 {A ι : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] {n : ℕ} (x : ι → A)
    (h : Algebra.IsIntegral (Algebra.adjoin ℂ (range x)) A) {q : Fin n → A} (a : AlgebraicIndependent ℂ q) :
    ∃ j : Fin n → ι, AlgebraicIndependent ℂ fun i => x (j i) := by
  obtain ⟨t, t1, t2⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (range x)
  obtain ⟨f⟩ := (Cardinal.le_def _ _).1 (a.cardinalMk_le_trdeg.trans_eq t2.cardinalMk_eq_trdeg.symm)
  choose j hj using fun i => t1 (f i).2
  exact ⟨j, by simp only [hj]; exact t2.1.comp f f.injective⟩
theorem w389093 {κ κ' : Type} {S : Set (κ → ℂ)} {n : ℕ} (p : (vanishingIdeal ℂ S).IsPrime) (e : κ' → κ)
    (h : ∀ i, IsIntegral (Algebra.adjoin ℂ (range fun i => Ideal.Quotient.mkₐ ℂ (vanishingIdeal ℂ S) (X (e i))))
      (Ideal.Quotient.mkₐ ℂ (vanishingIdeal ℂ S) (X i)))
    (r : ∀ j : Fin (n + 1) → κ', ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧ ∀ x ∈ S, eval (fun i => x (e (j i))) R = 0) :
    w879198 S n := fun q => by
  have k : ∀ (q : Fin (n + 1) → MvPolynomial κ ℂ) R, aeval (fun i => Ideal.Quotient.mkₐ ℂ (vanishingIdeal ℂ S) (q i)) R = 0 ↔
      aeval q R ∈ vanishingIdeal ℂ S := fun q R => by
    rw [← comp_aeval_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  have : Algebra.IsIntegral (Algebra.adjoin ℂ (range fun i => Ideal.Quotient.mkₐ ℂ (vanishingIdeal ℂ S) (X (e i))))
      (MvPolynomial κ ℂ ⧸ vanishingIdeal ℂ S) := ⟨fun a => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ _ a
    induction P using MvPolynomial.induction_on with
    | C c => exact IsIntegral.tower_top (isIntegral_algebraMap (x := c))
    | add _ _ a b => rw [map_add]; exact a.add b
    | mul_X _ i a => rw [map_mul]; exact a.mul (h i)⟩
  by_contra z
  obtain ⟨j, hj⟩ := w030184 _ this (algebraicIndependent_iff.2 fun R u => by_contra fun v => z ⟨R, v, (k q R).1 u⟩)
  obtain ⟨R, w575353, hR⟩ := r j
  refine w575353 (algebraicIndependent_iff.1 hj R ((k (fun i => X (e (j i))) R).2 fun x u => ?_))
  rw [comp_aeval_apply]
  simpa using hR x u
theorem w268552 : w442670 := fun κ _ S n P p m h r => w389093 p Sum.inl (by
  rintro (i | i)
  · exact w465756 _ i
  refine w110703 _ _ P m ?_
  have e : (aeval (R := ℂ) fun i => Ideal.Quotient.mkₐ ℂ (vanishingIdeal ℂ S) (X (Sum.inl i))).toRingHom =
      (Ideal.Quotient.mk _).comp (rename Sum.inl).toRingHom := ringHom_ext
    (fun c => (aeval_C _ c).trans (congrArg (Ideal.Quotient.mk _) (rename_C _ c)).symm)
    fun i => (aeval_X _ i).trans (congrArg (Ideal.Quotient.mk _) (rename_X _ i)).symm
  rw [e, Ideal.Quotient.mkₐ_eq_mk, ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
  refine fun x u => (Polynomial.hom_eval₂ P _ (eval x) _).trans ?_
  rw [← h x u, Polynomial.eval_map, eval_X]
  congr 1
  exact ringHom_ext (fun c => by simp) fun i => by simp) fun j => (r fun i => X (j i)).imp fun R a => ⟨a.1, fun x u => by
    have := a.2 _ ⟨x, u, rfl⟩
    rw [comp_aeval_apply] at this
    simpa using this⟩
theorem v113605 {κ : Type} (b : κ → ℕ) {u : w295602 D.n ℝ → κ → ℂ} (h : ∀ i, D.w750543 fun y => u y i) {S : Set (w295602 D.n ℝ)}
    (i : D.w346320 S) (n : S.Nonempty) : (vanishingIdeal ℂ (v990159 b u S)).IsPrime := by
  let R := (w499379 D).map (Pi.ringHom fun y : S => Pi.evalRingHom (fun _ => ℂ) y.1)
  have := n.to_subtype
  have : NoZeroDivisors R := ⟨by
    rintro ⟨_, f, a, rfl⟩ ⟨_, f', a', rfl⟩ z
    exact (i f f' a a' fun y v => congrFun (congrArg Subtype.val z) ⟨y, v⟩).imp
      (fun w => Subtype.ext (funext fun y => w y.1 y.2)) fun w => Subtype.ext (funext fun y => w y.1 y.2)⟩
  have := NoZeroDivisors.to_isDomain R
  let φ : MvPolynomial κ ℂ →+* Polynomial R := eval₂Hom (Polynomial.C.comp ((Pi.constRingHom S ℂ).codRestrict R
    fun z => ⟨_, (w605324 z).1, rfl⟩)) fun j => Polynomial.X ^ b j * Polynomial.C ⟨_, _, h j, rfl⟩
  have e : ∀ (y : S) s P, ((φ P).map ((Pi.evalRingHom _ y).comp R.subtype)).eval s =
      aeval (fun j => s ^ b j * u y j) P := fun y s P => by
    induction P using MvPolynomial.induction_on with
    | C c => simp [φ]
    | add _ _ a b => rw [map_add, map_add, Polynomial.map_add, Polynomial.eval_add, a, b]
    | mul_X _ j a =>
      rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, a, aeval_X]
      congr 1
      simp only [φ, coe_eval₂Hom, eval₂_X, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      rfl
  convert RingHom.ker_isPrime φ using 1
  refine Ideal.ext fun P => ⟨fun a => Polynomial.ext fun k => Subtype.ext (funext fun y => ?_), fun a => ?_⟩
  · exact (Polynomial.coeff_map ((Pi.evalRingHom _ y).comp R.subtype) k).symm.trans (congrArg (·.coeff k)
      (Polynomial.eq_zero_of_infinite_isRoot _ ((finite_singleton (0 : ℂ)).infinite_compl.mono fun s v =>
        (e y s P).trans (a _ ⟨s, v, y.1, y.2, fun _ => rfl⟩))))
  · rintro x ⟨s, -, y, v, w⟩
    rw [funext w, ← e ⟨y, v⟩, RingHom.mem_ker.1 a, Polynomial.map_zero, Polynomial.eval_zero]
theorem w529582 {U y} (h : D.w496948 U y) : y ∈ D.v460018 U y := ⟨h.1, (sub_self y).symm ▸ zero_mem _⟩
theorem w475112 {m : ℕ} (R : MvPolynomial (Fin m) ℂ) : ∃ (Q : MvPolynomial (Fin (m + 1)) ℂ) (d : ℕ), ∀ (c : ℂ) (x : Fin m → ℂ),
    eval (Fin.cons c (c • x) : Fin (m + 1) → ℂ) Q = c ^ d * eval x R := by
  refine ⟨∑ k ∈ Finset.range (R.totalDegree + 1), X 0 ^ (R.totalDegree - k) * rename Fin.succ (homogeneousComponent k R),
    R.totalDegree, fun c x => ?_⟩
  rw [← congrArg (eval x) (sum_homogeneousComponent R), map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k u => ?_
  rw [map_mul, map_pow, eval_X, eval_rename, show (Fin.cons c (c • x) : Fin (m + 1) → ℂ) ∘ Fin.succ = c • x from rfl,
    w615984 (homogeneousComponent_isHomogeneous k R), Fin.cons_zero, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 u)]
theorem rel (w456038 : w810138.F.v575289) (w475049 : w810138.F.v952115) (w595371 : w810138.F.w738794) {A κ : Type} [Fintype κ] {Y W : Set A} {θ : A → κ → ℂ} {𝒯 c₀}
    (m : w810138.F.v827334 Y θ 𝒯) (v : w810138.F.w989219 Y (w810138.F.w357546 θ) W) (z : ∃ x ∈ W, θ x c₀ ≠ 0) {r : ℕ}
    (d : w810138.F.dim Y (w810138.F.w357546 θ) W ≤ r) (j : Fin (r + 1) → κ) : ∃ R : MvPolynomial (Fin (r + 1)) ℂ, R ≠ 0 ∧
      ∀ x ∈ W, θ x c₀ ≠ 0 → eval (fun i => w810138.F.v343061 θ c₀ x (j i)) R = 0 := by
  by_contra n
  have a := ((w456038 κ _ (((w475049 A κ Y θ 𝒯 m).2 c₀).1 W v z).1).1 (r + 1)).2 ⟨j, fun R u => by_contra fun w =>
    n ⟨R, w, fun x p q => by
      have := u _ ⟨x, ⟨p, q⟩, rfl⟩
      rw [aeval_rename] at this
      exact this⟩⟩
  rw [← (w595371 A κ Y θ 𝒯 m).2 W c₀ v z] at a
  omega
theorem w928543 {A κ : Type} {S : Set A} {θ : A → κ → ℂ} {r : ℕ} (j : Fin (r + 1) → κ) (h : (∃ x ∈ S, θ x (j 0) ≠ 0) →
    ∃ R : MvPolynomial (Fin r) ℂ, R ≠ 0 ∧ ∀ x ∈ S, θ x (j 0) ≠ 0 → eval (fun i => w810138.F.v343061 θ (j 0) x (j i.succ)) R = 0) :
    ∃ R : MvPolynomial (Fin (r + 1)) ℂ, R ≠ 0 ∧ ∀ x ∈ v990159 (fun _ => 1) θ S, eval (fun i => x (j i)) R = 0 := by
  by_cases z : ∃ x ∈ S, θ x (j 0) ≠ 0
  swap
  · exact ⟨X 0, X_ne_zero 0, fun x ⟨s, _, p, u, e⟩ => (eval_X _).trans ((e _).trans
      (mul_eq_zero_of_right _ (by_contra fun n => z ⟨p, u, n⟩)))⟩
  obtain ⟨R, w575353, r1⟩ := h z
  obtain ⟨Q, _, e⟩ := w475112 R
  refine ⟨X 0 * Q, mul_ne_zero (X_ne_zero 0) fun q => w575353 (MvPolynomial.funext fun x => by simpa [q] using (e 1 x).symm),
    fun x ⟨s, _, p, u, w⟩ => ?_⟩
  rw [map_mul, eval_X, mul_eq_zero, or_iff_not_imp_left]
  intro n
  have n' := right_ne_zero_of_mul ((w _).symm.trans_ne n)
  have h2 : (fun i => x (j i)) = Fin.cons (x (j 0)) (x (j 0) • fun i => w810138.F.v343061 θ (j 0) p (j i.succ)) :=
    _root_.funext (Fin.cases rfl fun i => by
      show x (j i.succ) = x (j 0) * (θ p (j i.succ) / θ p (j 0))
      rw [w (j i.succ), w (j 0), mul_assoc, mul_div_cancel₀ _ n'])
  rw [h2, e, r1 p u n', mul_zero]
theorem w439201 : w627337 := fun w456038 w475049 w595371 w924829 al D M κ _ θ 𝒯 m0 w894543 b U y N => by
  obtain ⟨v, d⟩ := al D M κ θ 𝒯 m0 w894543 b U y N
  have w415444 : D.v460018 U y ⊆ w059429 (D.w499190 M) (D.v460018 U y) := fun x u => ⟨1, one_mem _, x, u, (v834731 x).symm⟩
  have p := v113605 (fun _ => 1) (fun i => (b.w499379 i).1) (w924829 D U y N).2.2.2.2.2.2.2.1 ⟨y, w529582 N⟩
  generalize D.w457948 U y = m at d ⊢
  exact w389093 p (fun i => i) (fun i => w465756 (fun i => Ideal.Quotient.mkₐ ℂ _ (X i)) i) fun j => w928543 j fun ⟨x, u, z⟩ =>
    (rel w456038 w475049 w595371 b.model v ⟨x, w415444 u, z⟩ d.le fun i => j i.succ).imp fun R a => ⟨a.1, fun x u => a.2 x (w415444 u)⟩

theorem int : w154741 := fun lv ho nu D M κ _ θ 𝒯 _ _ _ k b Λ u w204465 ⟨_, w338389⟩ ⟨le, w379032⟩ l => by
  classical
  have K := (nu D).2 (D.w499190 M) fun _ v => w648609 lv (v905798 lv v)
  have := Fintype.ofFinite (D.w499190 M ⧸ Λ.subgroupOf (D.w499190 M))
  let sl := fun γ : D.w499190 M => v805736.w418758.w408590 (fun γ : D.w499190 M => v089970 γ.1) (fun γ => D.w825404 (v930430 D γ.1)) (k * b) u γ
  have s1 : ∀ γ δ, ∀ y ∈ D.X, sl γ (v089970 δ.1 y) = D.w825404 (v930430 D δ.1) y ^ (k * b) * sl (γ * δ) y := fun γ δ y v => by
    simp only [sl, v805736.w418758.w408590]
    rw [(K.mul γ δ y v).1, (K.mul γ δ y v).2, mul_pow, ← mul_div_assoc, mul_comm (D.w825404 _ y ^ _),
      mul_div_mul_right _ _ (pow_ne_zero _ (K.w833129 δ v))]
  have s0 : ∀ s : D.w499190 M, s.1 ∈ Λ → ∀ y ∈ D.X, sl s y = u y := fun s w y v =>
    (div_eq_iff (pow_ne_zero _ (K.w833129 s v))).2 ((l s.1 w y v).trans (mul_comm _ _))
  have s2 : ∀ γ : D.w499190 M, ∀ y ∈ D.X, sl (γ : _ ⧸ Λ.subgroupOf (D.w499190 M)).out⁻¹ y = sl γ⁻¹ y := fun γ y v => by
    obtain ⟨s, e⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf (D.w499190 M)) γ
    refine mul_left_cancel₀ (pow_ne_zero (k * b) (K.w833129 γ⁻¹ v)) ?_
    rw [e, _root_.mul_inv_rev, ← s1 _ _ y v, s0 _ (Λ.inv_mem s.2) _ (K.mem _ y v), ← s0 1 Λ.one_mem _ (K.mem _ y v),
      s1 _ _ y v, one_mul]
  have w624511 : ∀ γ, sl γ ∈ w457948 D := fun γ => by
    obtain ⟨C, n, n0, hC⟩ := K.dec
    have := mul_mem (w112835 ho (v905798 lv γ.2) w204465) (pow_mem (w807794 (k := 1) nu (w433509 ((ho D).1 _) fun y v => K.w833129 γ v)
      (w507898.2 ⟨max 1 C, fun y v => by
        obtain ⟨p, q⟩ := K.pos _ (K.mem γ y v)
        rw [pow_one, ← K.w317477 γ y v, Pi.inv_apply, norm_inv, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 (K.w833129 γ v))]
        exact (le_total _ 1).elim le_max_of_le_left fun w => le_max_of_le_right (((le_self_pow₀ w n0.ne').trans
          (le_mul_of_one_le_right (by positivity) q)).trans (hC _ (K.mem γ y v)))⟩)) (k * b))
    rwa [inv_pow] at this
  let N := Finset.card (Finset.univ : Finset (D.w499190 M ⧸ Λ.subgroupOf (D.w499190 M)))
  let c := fun (i : ℕ) (s : ℂ) y => (∏ q : _ ⧸ Λ.subgroupOf (D.w499190 M),
    (Polynomial.X + Polynomial.C (s * -sl q.out⁻¹ y))).coeff i
  have c1 : ∀ i ≤ N, ∀ s y, c i s y = s ^ (N - i) * c i 1 y := fun i h s y => by
    simp only [c, Finset.prod_X_add_C_coeff _ _ h, Finset.mul_sum, one_mul]
    exact Finset.sum_congr rfl fun t w => by
      rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.1 w).2]
  choose P p1 p2 using fun i : Fin N => (w338389 (b * (N - i)) (c i 1)).1 ⟨by
    simp only [c, Finset.prod_X_add_C_coeff _ _ i.2.le, one_mul]
    exact w473002 (R := w457948 D) fun t _ => w755863 fun q _ => neg_mem (w624511 _), fun δ w y v => by
      rw [← mul_assoc k, pow_mul, ← c1 i i.2.le]
      refine congrArg (fun p : Polynomial ℂ => p.coeff i) (Fintype.prod_equiv (MulAction.toPerm (⟨δ, w⟩⁻¹ : D.w499190 M)) _ _ fun q => ?_)
      rw [MulAction.toPerm_apply, ← MulAction.Quotient.coe_smul_out, s2 _ y v, smul_eq_mul, _root_.mul_inv_rev, inv_inv,
        one_mul, s1 _ ⟨δ, w⟩ y v, mul_neg]
      rfl⟩
  refine ⟨_, Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt P), fun s y v => ?_⟩
  have m := Polynomial.monic_prod_of_monic Finset.univ (fun q : _ ⧸ Λ.subgroupOf (D.w499190 M) =>
    Polynomial.X + Polynomial.C (s ^ b * -sl q.out⁻¹ y)) fun _ _ => Polynomial.monic_X_add_C _
  have e := congrArg (Polynomial.eval (s ^ b * u y)) m.as_sum
  rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ ((1 : D.w499190 M) : _ ⧸ Λ.subgroupOf (D.w499190 M))) (by
    simp [s2 1 y v, s0 1 Λ.one_mem y v]), Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _,
    Finset.sum_congr rfl fun _ _ => Polynomial.natDegree_X_add_C _, ← Finset.card_eq_sum_ones, Finset.sum_range] at e
  rw [e, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
  refine congrArg (fun z => Polynomial.eval _ (_ + z)) (Finset.sum_congr rfl fun i _ => ?_)
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, w615984 (p1 i), ← p2 i y v, pow_mul,
    ← c1 i i.2.le]

theorem w652765 {n : ℕ} (γ : w473129 n) : Continuous (v089970 γ) := continuous_const.matrix_mulVec continuous_id
theorem v037707 (lv : F.w249175) (w331580 : F.w410663) (cl : IsClosed D.X) {M : ℕ} {Λ U y} (f : w049370 D M Λ) (N : D.w496948 U y) {C : Set (w295602 D.n ℝ)}
    (c1 : C ⊆ D.X) (c2 : IsCompact C) : ∃ K ⊆ D.v460018 U y, IsCompact K ∧ ∀ x ∈ D.v460018 U y, x ∈ w059429 (D.w499190 M) C → x ∈ w059429 Λ K := by
  have := f.2
  let φ := fun γ : D.w499190 M => (v089970 γ.1 '' D.v460018 U y, (γ : _ ⧸ Λ.subgroupOf (D.w499190 M)))
  have h := (((w331580 D U y N).1 C c1 c2).prod finite_univ).image (Function.invFun φ)
  refine ⟨_, inter_subset_right, (h.isCompact_biUnion fun γ _ => c2.image (w652765 γ.1⁻¹)).inter_right
    (cl.inter ((w398963 U).closed_of_finiteDimensional.preimage (continuous_sub_right y))), ?_⟩
  rintro _ u ⟨γ, g, x, v, rfl⟩
  have m : x ∈ (φ ⟨γ, g⟩⁻¹).1 := ⟨_, u, w303234 γ x⟩
  have e := Function.invFun_eq (f := φ) ⟨⟨γ, g⟩⁻¹, rfl⟩
  obtain ⟨p, p1, p2⟩ := (congrArg Prod.fst e).ge m
  have e2 : ((⟨γ, g⟩⁻¹ : D.w499190 M) : _ ⧸ Λ.subgroupOf (D.w499190 M)) = (Function.invFun φ (φ ⟨γ, g⟩⁻¹) : D.w499190 M) :=
    (congrArg Prod.snd e).symm
  refine ⟨_, Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 e2), p, ⟨mem_biUnion (mem_image_of_mem _ (x := φ ⟨γ, g⟩⁻¹)
    ⟨⟨⟨_, v905798 lv (inv_mem g), rfl⟩, x, m, v⟩, trivial⟩) ⟨x, v, (congrArg _ p2.symm).trans (w303234 _ p)⟩, p1⟩, ?_⟩
  rw [← p2, ← w963817, inv_inv]
  rfl
theorem w665838 {M k b : ℕ} {κ : Type} {θ : w295602 D.n ℝ → κ → ℂ} {Λ u} (w : w654877 D M θ k) (le : Λ ≤ D.w499190 M)
    (l : w403676 D Λ (k * b) u) {γ} (g : γ ∈ Λ) {x} (v : x ∈ D.X) (i : κ ⊕ Unit) :
    Sum.elim (θ (v089970 γ x)) (fun _ => u (v089970 γ x)) i = (D.w825404 (v930430 D γ) x ^ k) ^ Sum.elim (fun _ => 1) (fun _ => b) i *
      Sum.elim (θ x) (fun _ => u x) i := by
  rw [← pow_mul]
  rcases i with i | i
  exacts [((w.2 1 fun y => θ y i).2 ⟨X i, isHomogeneous_X ℂ i, fun _ _ => (eval_X i).symm⟩).2 γ (le g) x v, l γ g x v]

theorem v748064 : w178750 := fun fl lv w924829 w497427 w331580 _ ch ho _ w144888 lo w575353 it w344810 D M κ _ θ 𝒯 m0 w894543 B k b Λ U y u w204465 w f l N => by
  intro A x hx x0 ⟨T, hT, w124289⟩
  obtain ⟨i₀, x0⟩ := Function.ne_iff.1 x0
  have hU : ∀ i : κ ⊕ Unit, D.w750543 fun x => Sum.elim (θ x) (fun _ => u x) i := Sum.rec (fun i => (B.w499379 i).1) fun _ => w204465.1
  have p : (vanishingIdeal ℂ A).IsPrime := v113605 _ hU (w924829 D U y N).2.2.2.2.2.2.2.1 ⟨y, w529582 N⟩
  have a1 : ∀ {z : κ ⊕ Unit → ℂ} {s : ℂ} {q}, (∀ i, z i = s ^ Sum.elim (fun _ => 1) (fun _ => b) i *
      Sum.elim (θ q) (fun _ => u q) i) → z ∘ Sum.inl = s • θ q := fun e => funext fun i => by simpa using e (.inl i)
  obtain ⟨P, p1, p2⟩ := it D M κ θ 𝒯 m0 w894543 B k b Λ u w204465 w f l
  have ev : ∀ z : κ ⊕ Unit → ℂ, eval z (X (.inl i₀) * ∏ i ∈ T, X (.inl i)) = z (.inl i₀) * ∏ i ∈ T, z (.inl i) :=
    fun z => by simp
  refine fl _ _ (X (.inl i₀) * ∏ i ∈ T, X (.inl i)) (D.w457948 U y + 1) A p rfl (w344810 κ A _ P p p1 (fun z ⟨s, _, q, v, e⟩ => by
    rw [a1 e, e]; exact p2 s q v.1) fun q => (w575353 D M κ θ 𝒯 m0 w894543 B U y N q).imp fun R a => ⟨a.1, fun _ ⟨z, ⟨s, s0, q, v, e⟩, t⟩ =>
      a.2 _ ⟨s, s0, q, v, fun i => t ▸ e (.inl i)⟩⟩) (fun x hx e => ?_) ?_ x hx ((ev x).trans_ne (mul_ne_zero x0 w124289))
  · rw [ev] at e
    obtain ⟨ε, ε0, hε⟩ := exists_pos_mul_lt (norm_pos_iff.2 (right_ne_zero_of_mul e)) (‖x ∘ Sum.inl‖ ^ T.card)
    obtain ⟨C, c1, c2, w915672⟩ := lo D M κ θ 𝒯 m0 w894543 B ε ε0
    obtain ⟨K, w456038, w475049, w303567⟩ := v037707 lv w331580 (ch D).2.2.1 f N c1 c2
    have w130284 := fun i => ((ho D).2.1 _ (hU i)).1.mono fun _ v => (w456038 v).1
    obtain ⟨δ, δ0, hδ⟩ := w475049.exists_forall_le' (f := fun q => ‖θ q‖) (continuousOn_pi.2 fun i => w130284 (.inl i)).norm
      fun q v => norm_pos_iff.2 (B.model.ne q (w456038 v).1)
    obtain ⟨⟨s, q⟩, ⟨-, v⟩, rfl⟩ := (((isCompact_closedBall (0 : ℂ) ((‖x ∘ Sum.inl‖ + 1) / δ)).prod w475049).image_of_continuousOn
      (f := fun a i => a.1 ^ Sum.elim (fun _ => 1) (fun _ : Unit => b) i * Sum.elim (θ a.2) (fun _ => u a.2) i)
      (continuousOn_pi.2 fun i => (continuous_fst.pow _).continuousOn.mul
        ((w130284 i).comp continuousOn_snd fun _ v => v.2))).isClosed.closure_subset (closure_mono (by
        rintro z ⟨⟨w617143, w020316⟩, s, s0, q, v, t⟩
        obtain ⟨γ, g, q', v', rfl⟩ := w303567 q v (w915672 T hT q v.1 ((w796738 s0).1 (by
          rw [← a1 t]; exact ((mul_comm _ _).trans_lt w617143).le)))
        simp only [w665838 w f.1 l g (w456038 v').1, ← mul_assoc, ← mul_pow] at t
        refine ⟨(_, q'), ⟨mem_closedBall_zero_iff.2 ((le_div_iff₀ δ0).2 ?_), v'⟩, (funext t).symm⟩
        exact (mul_le_mul_of_nonneg_left (hδ _ v') (norm_nonneg _)).trans
          (((norm_smul _ _).symm.trans (congrArg _ (a1 t).symm)).trans_le (le_of_lt w020316)))
      (((isOpen_lt (f := fun z : κ ⊕ Unit → ℂ => ‖z ∘ Sum.inl‖ ^ T.card * ε) (g := fun z => ‖∏ i ∈ T, (z ∘ Sum.inl) i‖)
        (by fun_prop) (by fun_prop)).inter (isOpen_lt (f := fun z : κ ⊕ Unit → ℂ => ‖z ∘ Sum.inl‖)
          (g := fun _ => ‖x ∘ Sum.inl‖ + 1) (by fun_prop) (by fun_prop))).inter_closure ⟨⟨hε, lt_add_one ‖x ∘ Sum.inl‖⟩, hx⟩))
    exact ⟨s, fun z => e (by simp [z]), q, w456038 v, fun _ => rfl⟩
  rintro x ⟨s, s0, q, v, e⟩ -
  obtain ⟨n1, w570428⟩ := (w497427 D U y N).1 q v
  rw [← w570428]
  obtain ⟨r, Φ, w575353, w085608, f1, f2, w207706⟩ := w144888 D M κ θ 𝒯 m0 w894543 B U q n1
  have r1 := lt_min w575353 (norm_pos_iff.2 s0)
  have w344057 : ∀ z ∈ ball (0 : Fin (D.w457948 U q + 1) → ℂ) (min r ‖s‖), Fin.tail z ∈ ball (0 : Fin (D.w457948 U q) → ℂ) r :=
    fun z t => mem_ball_zero_iff.2 (((pi_norm_le_iff_of_nonneg (x := Fin.tail z)
      (norm_nonneg z)).2 fun i => norm_le_pi_norm z (Fin.succ i)).trans_lt
      ((mem_ball_zero_iff.1 t).trans_le (min_le_left _ _)))
  have d : DifferentiableOn ℂ (fun (z : Fin (D.w457948 U q + 1) → ℂ) i => (s + z 0) ^ Sum.elim (fun _ => 1) (fun _ : Unit => b) i *
      Sum.elim (θ (Φ (Fin.tail z))) (fun _ => u (Φ (Fin.tail z))) i) (ball 0 (min r ‖s‖)) :=
    differentiableOn_pi.2 fun i => (((differentiable_apply 0).const_add s).pow _).differentiableOn.mul ((f2 _ (hU i)).comp
      (differentiable_pi.2 fun j => differentiable_apply j.succ).differentiableOn w344057)
  refine ⟨_, _, r1, funext fun i => ?_, d, ?_, fun z t => ⟨_, fun c => ?_, _, ⟨(f1 _ (w344057 z t)).1,
    sub_add_sub_cancel _ q y ▸ add_mem (f1 _ (w344057 z t)).2 v.2⟩, fun _ => rfl⟩⟩
  · rw [e, Pi.zero_apply, add_zero]
    exact congrArg (fun x => _ * Sum.elim (θ x) (fun _ => u x) i) w085608
  · let π : (κ ⊕ Unit → ℂ) →L[ℂ] (κ → ℂ) := ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (.inl j)
    have h := w207706 s s0
    rw [((π.hasFDerivAt.comp 0 (d.differentiableAt (ball_mem_nhds 0 r1)).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (a1 fun _ => rfl).symm)).fderiv, ContinuousLinearMap.coe_comp'] at h
    exact h.of_comp
  · exact ((norm_le_pi_norm z 0).trans_lt ((mem_ball_zero_iff.1 t).trans_le (min_le_right _ _))).ne
      (by rw [eq_neg_of_add_eq_zero_right c, norm_neg])

end w581521.v568754
