import P.M26042
import P.M48259
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610.w801913
open MvPolynomial IntermediateField AlgebraicIndependent Cardinal
noncomputable section
variable {k E K Ω Ω' ι σ : Type} [Field k] [Field E] [Field K] [Field Ω] [Field Ω']

theorem v469795 (κ : Type) [CommRing κ] [Algebra κ K] [FaithfulSMul κ K] {α : Type} (f : α → K) : ∃ J : Set α,
    AlgebraicIndependent κ (fun i : J => f i) ∧ ∀ i, IsAlgebraic (Algebra.adjoin κ (f '' J)) (f i) := by
  obtain ⟨t, ht⟩ := (matroid κ K).exists_isBasis (Set.range f) (Set.subset_univ _)
  obtain ⟨h1, h2, h3⟩ := matroid_isBasis_iff.1 ht
  obtain ⟨J, rfl, w513829⟩ := Set.exists_image_eq_injOn_of_subset_range h2
  exact ⟨J, (algebraicIndependent_image w513829).2 h1, fun i => h3 _ ⟨i, rfl⟩⟩
section
variable [Algebra k K] {A : Type} [CommRing A] [Algebra k A]
theorem w571802 (s : Set K) (z : K) : z ∈ (matroid k K).closure s ↔ IsAlgebraic (Algebra.adjoin k s) z := by
  rw [matroid_closure_eq]
  rfl
theorem w781881 (ψ : A →ₐ[k] K) (hψ : Function.Injective ψ) (t : Set K) (h : ∀ a, ψ a ∈ (matroid k K).closure t) :
    Algebra.trdeg k A ≤ #t := by
  haveI := ψ.toRingHom.domain_nontrivial
  haveI := hψ.noZeroDivisors ψ (map_zero _) (map_mul _)
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis k A
  have hi := hB.1.map' hψ
  rw [← hB.cardinalMk_eq_trdeg, ← Cardinal.mk_range_eq _ hi.injective]
  exact (Matroid.Indep.cardinalMk_le_cRk_of_subset (M := matroid k K) hi.to_subtype_range
    (Set.range_subset_iff.2 fun b => h _)).trans ((Matroid.cRk_closure _ _).le.trans (Matroid.cRk_le_cardinalMk _ _))
theorem w343382 (L : IntermediateField k K) {x : σ → K} (hx : AlgebraicIndependent k x) (h : ∀ i, x i ∈ L) :
    #σ ≤ Algebra.trdeg k L :=
  (AlgebraicIndependent.of_comp (x := fun i => (⟨x i, h i⟩ : L)) L.val hx).cardinalMk_le_trdeg
theorem w345936 (ψ : A →ₐ[k] K) (hψ : Function.Injective ψ) (s : Set K) (h : ∀ a, IsAlgebraic (adjoin k s) (ψ a)) :
    Algebra.trdeg k A ≤ v159054 k s := by
  obtain ⟨J, h1, h2⟩ := v469795 k (Subtype.val : s → K)
  exact (w781881 ψ hψ _ fun a => Matroid.closure_subset_closure_of_subset_closure
    (fun z hz => (w571802 _ _).2 (h2 ⟨z, hz⟩)) ((w571802 _ _).2 (isAlgebraic_adjoin_iff.1 (h a)))).trans
      (Cardinal.mk_image_le.trans (w343382 _ h1 fun i => subset_adjoin _ _ i.1.2))
end

variable [Algebra E Ω] {O : ValuationSubring Ω} {x : σ → Ω}
def w413139 (E : Type) [Field E] [Algebra E Ω] (O : ValuationSubring Ω) (x : σ → Ω) : Prop := ∀ P : MvPolynomial σ E, P ≠ 0 →
  ∃ α ∈ P.support, O.valuation (aeval x P) = O.valuation (algebraMap E Ω (P.coeff α))
theorem w290733 {κ : Type} [CommRing κ] [Algebra κ K] (ρ : O →+* K) (hρ : ∀ a : O, ρ a = 0 ↔ O.valuation a < 1)
    (hκ : ∀ (a : E) (h : algebraMap E Ω a ∈ O), ∃ c : κ, algebraMap κ K c = ρ ⟨_, h⟩) (x : σ → O)
    (hx : AlgebraicIndependent κ fun i => ρ (x i)) : w413139 E O fun i => (x i : Ω) := fun P hP => by
  classical
  obtain ⟨α, hα, hmax⟩ := Finset.exists_max_image P.support (fun β => O.valuation (algebraMap E Ω (P.coeff β)))
    (support_nonempty.2 hP)
  have h0 : algebraMap E Ω (P.coeff α) ≠ 0 := (_root_.map_ne_zero _).2 (mem_support_iff.1 hα)
  have hm : ∀ β, algebraMap E Ω (P.coeff β / P.coeff α) ∈ O := fun β => by
    rw [map_div₀, ← v759039 O h0]
    by_cases h : β ∈ P.support
    · exact hmax β h
    · simp [notMem_support_iff.1 h]
  choose c hc using fun β => hκ _ (hm β)
  obtain ⟨w, hw⟩ : ∃ w : O, w = ∑ β ∈ P.support, ⟨_, hm β⟩ * ∏ i ∈ β.support, x i ^ β i := ⟨_, rfl⟩
  have h1 : (w : Ω) = aeval (fun i => (x i : Ω)) P / algebraMap E Ω (P.coeff α) := by
    have := congrArg (algebraMap O Ω) hw
    simp only [map_sum, map_mul, map_prod, map_pow] at this
    rw [aeval_def, eval₂_eq, Finset.sum_div]
    refine this.trans (Finset.sum_congr rfl fun β _ => ?_)
    rw [mul_div_right_comm, ← map_div₀ (algebraMap E Ω)]
    rfl
  have h2 : ρ w ≠ 0 := fun e => by
    have h3 := hx.eq_zero_of_aeval_eq_zero (∑ β ∈ P.support, monomial β (c β)) (by
      rw [← e, hw]
      simp only [map_sum, map_mul, map_prod, map_pow, aeval_monomial, hc, Finsupp.prod])
    have h4 : c α = 0 := by
      simpa [coeff_sum, coeff_monomial, mem_support_iff.1 hα] using congrArg (fun R : MvPolynomial σ κ => R.coeff α) h3
    have h5 := (hρ _).1 ((hc α).symm.trans (by rw [h4, map_zero]))
    simp [mem_support_iff.1 hα] at h5
  have h3 := le_antisymm (v815630 w.2) (not_lt.1 (mt (hρ w).2 h2))
  rw [h1, map_div₀, div_eq_one_iff_eq ((_root_.map_ne_zero _).2 h0)] at h3
  exact ⟨α, hα, h3⟩
theorem w413139.v255836 (h : w413139 E O x) : AlgebraicIndependent E x := algebraicIndependent_iff.2 fun P hP => by
  by_contra h0
  obtain ⟨α, hα, e⟩ := h P h0
  rw [hP, map_zero, eq_comm, _root_.map_eq_zero, _root_.map_eq_zero] at e
  exact mem_support_iff.1 hα e
theorem w413139.val (h : w413139 E O x) {a : Ω} (ha : a ∈ adjoin E (Set.range x)) :
    ∃ b : E, O.valuation a = O.valuation (algebraMap E Ω b) := by
  have key : ∀ P : MvPolynomial σ E, ∃ b : E, O.valuation (aeval x P) = O.valuation (algebraMap E Ω b) := fun P => by
    by_cases h0 : P = 0
    · exact ⟨0, by rw [h0, map_zero (aeval x), map_zero (algebraMap E Ω)]⟩
    · exact (h P h0).elim fun _ e => ⟨_, e.2⟩
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_range_iff E x a).1 ha
  obtain ⟨b, hb⟩ := key P
  obtain ⟨b', hb'⟩ := key Q
  exact ⟨b / b', by rw [map_div₀, map_div₀, map_div₀, hb, hb']⟩

theorem w658563 (A : Type) [CommRing A] [IsDomain A] [Algebra k A] : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (j : A →ₐ[k] K),
    Function.Injective j ∧ Algebra.trdeg k K = Algebra.trdeg k A ∧ ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (g : A →ₐ[k] Ω),
      Function.Injective g → ∃ φ : K →ₐ[k] Ω, ∀ a, φ (j a) = g a := by
  haveI := IsLocalization.isAlgebraic (FractionRing A) (nonZeroDivisors A)
  haveI := (faithfulSMul_iff_algebraMap_injective k A).2 (algebraMap k A).injective
  refine ⟨FractionRing A, inferInstance, inferInstance, IsScalarTower.toAlgHom k A _, IsFractionRing.injective A _, ?_,
    fun Ω _ _ g hg => ⟨IsFractionRing.liftAlgHom hg, fun a => IsFractionRing.lift_algebraMap (g := g.toRingHom) hg a⟩⟩
  rw [← trdeg_add_eq k A (A := FractionRing A), trdeg_eq_zero (R := A), add_zero]
theorem v424036 (P : Ideal (MvPolynomial ι k)) (hP : P.IsPrime) : ∃ (Ω₀ : Type) (_ : Field Ω₀) (_ : Algebra k Ω₀) (y₀ : ι → Ω₀),
    w001567 k y₀ = P ∧ Algebra.trdeg k Ω₀ = Algebra.trdeg k (MvPolynomial ι k ⧸ P) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : ι → Ω), w001567 k y = P → ∃ φ : Ω₀ →ₐ[k] Ω, y = φ ∘ y₀ := by
  obtain ⟨K, _, _, j, h1, h2, h3⟩ := w658563 (k := k) (MvPolynomial ι k ⧸ P)
  obtain ⟨π, hπ⟩ : ∃ π : MvPolynomial ι k →ₐ[k] K, ∀ Q, π Q = j (Ideal.Quotient.mk P Q) :=
    ⟨⟨j.toRingHom.comp (Ideal.Quotient.mk P), j.commutes⟩, fun _ => rfl⟩
  refine ⟨K, inferInstance, inferInstance, π ∘ X, Ideal.ext fun Q => ?_, h2, ?_⟩
  · rw [w001567, RingHom.mem_ker, ← aeval_unique π, hπ, map_eq_zero_iff j h1, Ideal.Quotient.eq_zero_iff_mem]
  · intro Ω _ _ y hy
    obtain ⟨φ, hφ⟩ := h3 Ω ⟨Ideal.Quotient.lift P (aeval y : MvPolynomial ι k →ₐ[k] Ω).toRingHom fun _ h => hy.ge h,
      (aeval y : MvPolynomial ι k →ₐ[k] Ω).commutes⟩ (RingHom.lift_injective_of_ker_le_ideal P _ hy.le)
    refine ⟨φ, funext fun i => ?_⟩
    show y i = φ (π (X i))
    rw [hπ, hφ]
    exact (aeval_X (R := k) y i).symm
variable [Algebra k Ω]
theorem v236429 [Algebra k Ω'] (φ : Ω →ₐ[k] Ω') (s : Set Ω) (a : Ω') :
    a ∈ adjoin k (φ '' s) ↔ ∃ b ∈ adjoin k s, φ b = a := by
  rw [← adjoin_map]
  rfl
theorem w825881 [Algebra k Ω'] (φ : Ω →ₐ[k] Ω') {O : ValuationSubring Ω'} {y : ι → Ω} {I : Ideal (MvPolynomial ι k)}
    (h : w082618 O (φ ∘ y) I) : w082618 (O.comap φ.toRingHom) y I :=
  ⟨fun c => show φ (algebraMap k Ω c) ∈ O from φ.commutes c ▸ h.1 c, h.2.1, fun P => (h.2.2 P).trans (by
    rw [w559312]
    exact iff_of_eq (congrArg (fun z => O.valuation z < 1) (comp_aeval_apply y φ P).symm))⟩
theorem w713358 (hO : Over k O) {y : ι → Ω} (h : ∀ i, y i ∈ O) (P : MvPolynomial ι k) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hO c
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (h i)

variable [Algebra k E] [IsScalarTower k E Ω]
theorem w667821 [Infinite k] [Finite ι] (x : σ → Ω) (y : ι → Ω) (h : ∀ i, IsAlgebraic (adjoin E (Set.range x)) (y i)) :
    ∃ s : Set E, s.Finite ∧ 0 ∉ s ∧ ∀ O : ValuationSubring Ω, Over k O → w413139 E O x →
      (∀ a ∈ s, O.valuation (algebraMap E Ω a) = 1) → ∀ a ∈ adjoin E (Set.range y),
        ∃ (r : ℕ) (b : E), O.valuation (a ^ ringExpChar k ^ r) = O.valuation (algebraMap E Ω b) := by
  haveI := ringExpChar.expChar k
  haveI : ExpChar (adjoin E (Set.range x)) (ringExpChar k) :=
    expChar_of_injective_ringHom ((algebraMap E _).comp (algebraMap k E)).injective _
  choose e he using fun i => w217993 (ringExpChar k) (h i)
  obtain ⟨W, h1, h2⟩ := w248128 (k := k) (F := adjoin E (Set.range x))
    (fun c => ⟨algebraMap E _ (algebraMap k E c), (IsScalarTower.algebraMap_apply k E Ω c).symm⟩) _
    (Set.finite_range fun i => y i ^ ringExpChar k ^ e i) (Set.forall_mem_range.2 he)
  choose P Q hPQ using fun w : adjoin E (Set.range x) => (mem_adjoin_range_iff E x w).1 w.2
  refine ⟨⋃ w ∈ W, (P w).coeffs ∪ (Q w).coeffs, h1.biUnion fun _ _ => (Finset.finite_toSet _).union (Finset.finite_toSet _),
    fun h0 => ?_, fun O hO hG hs a ha => ?_⟩
  · obtain ⟨w, -, h0⟩ := Set.mem_iUnion₂.1 h0
    exact h0.elim (zero_notMem_coeffs _) (zero_notMem_coeffs _)
  have hu : ∀ R : MvPolynomial σ E, (∀ a ∈ R.coeffs, O.valuation (algebraMap E Ω a) = 1) →
      aeval x R ∈ O ∧ (aeval x R)⁻¹ ∈ O := fun R hR => by
    by_cases h0 : R = 0
    · simp [h0]
    · obtain ⟨α, hα, e⟩ := hG R h0
      exact w623822 (e.trans (hR _ (coeff_mem_coeffs α (mem_support_iff.1 hα))))
  obtain ⟨-, h3⟩ := h2 O hO fun w hw => by
    show (w : Ω) ∈ O
    rw [hPQ, div_eq_mul_inv]
    exact mul_mem (hu _ fun a ha => hs a (Set.mem_biUnion hw (Or.inl ha))).1
      (hu _ fun a ha => hs a (Set.mem_biUnion hw (Or.inr ha))).2
  obtain ⟨L, hL⟩ : ∃ L, L = adjoin (adjoin E (Set.range x)) (Set.range fun i => y i ^ ringExpChar k ^ e i) := ⟨_, rfl⟩
  haveI : ExpChar L (ringExpChar k) := expChar_of_injective_ringHom (algebraMap (adjoin E (Set.range x)) L).injective _
  have h4 : a ∈ perfectClosure L Ω := by
    induction ha using adjoin_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact (mem_perfectClosure_iff_pow_mem (ringExpChar k)).2 ⟨e i, ⟨_, hL ▸ subset_adjoin _ _ ⟨i, rfl⟩⟩, rfl⟩
    | algebraMap c => exact (perfectClosure L Ω).algebraMap_mem ⟨_, L.algebraMap_mem (algebraMap E _ c)⟩
    | add _ _ _ _ p q => exact add_mem p q
    | inv _ _ p => exact inv_mem p
    | mul _ _ _ _ p q => exact mul_mem p q
  obtain ⟨r, l, hl⟩ := (mem_perfectClosure_iff_pow_mem (ringExpChar k)).1 h4
  obtain ⟨c, hc⟩ := h3 l (hL ▸ l.2)
  obtain ⟨b, hb⟩ := hG.val c.2
  exact ⟨r, b, hl ▸ hc.trans hb⟩
theorem v259702 {y : ι → Ω} {n : ℕ} (hn : Algebra.trdeg k (adjoin E (Set.range y)) ≤ (n + 1 : ℕ)) {I : Ideal (MvPolynomial ι k)}
    (hc : w082618 O y I) (hI : (n : Cardinal) ≤ Algebra.trdeg k (MvPolynomial ι k ⧸ I)) {a₀ : E} (h0 : a₀ ≠ 0)
    (h1 : O.valuation (algebraMap E Ω a₀) ≠ 1) : ∃ J : Set ι, w413139 E O (fun i : J => y i) ∧
      ∀ i, IsAlgebraic (adjoin E (Set.range fun i : J => y i)) (y i) := by
  obtain ⟨K, _, _, ρ, -, w770969, hρ, -⟩ := D.v711957 O hc.1
  obtain ⟨j, hj⟩ : ∃ j : O.comap (algebraMap E Ω) →+* O, ∀ a, (j a : Ω) = algebraMap E Ω a :=
    ⟨((algebraMap E Ω).comp (O.comap (algebraMap E Ω)).subtype).codRestrict O fun a => a.2, fun _ => rfl⟩
  have hk : ∀ c : k, algebraMap k E c ∈ O.comap (algebraMap E Ω) := fun c =>
    show algebraMap E Ω _ ∈ O from IsScalarTower.algebraMap_apply k E Ω c ▸ hc.1 c
  obtain ⟨κ, hκ⟩ : ∃ κ : Subalgebra k K, ∀ z, z ∈ κ ↔ ∃ a, ρ (j a) = z :=
    ⟨{ (ρ.comp j).rangeS with
      algebraMap_mem' := fun c => ⟨⟨_, hk c⟩, (congrArg ρ
        (Subtype.ext ((hj _).trans (IsScalarTower.algebraMap_apply k E Ω c).symm))).trans (w770969 c)⟩ }, fun _ => Iff.rfl⟩
  obtain ⟨yb, hyb⟩ : ∃ yb : ι → K, yb = fun i => ρ ⟨y i, hc.2.1 i⟩ := ⟨_, rfl⟩
  obtain ⟨J₁, a1, a2⟩ := v469795 k fun a => ρ (j a)
  obtain ⟨J, w747348, w583709⟩ := v469795 κ yb
  have G₁ := w290733 (E := k) ρ hρ (fun c _ => ⟨c, (w770969 c).symm⟩) (fun a : J₁ => j a) a1
  have G : w413139 E O fun i : J => y i := w290733 (κ := κ) ρ hρ (fun a h => ⟨⟨_, (hκ _).2 ⟨⟨a, h⟩, rfl⟩⟩,
    congrArg ρ (Subtype.ext (hj _))⟩) (fun i : J => ⟨y i, hc.2.1 i⟩) (by rw [hyb] at w747348; exact w747348)
  refine ⟨J, G, fun i => by_contra fun hi => ?_⟩
  have c1 : #(Option J₁) ≤ Algebra.trdeg k E := by
    refine (AlgebraicIndependent.of_comp (x := fun o : Option J₁ => o.elim a₀ fun a => (a.1 : E))
      (IsScalarTower.toAlgHom k E Ω) ?_).cardinalMk_le_trdeg
    have e : (IsScalarTower.toAlgHom k E Ω ∘ fun o : Option J₁ => o.elim a₀ fun a => (a.1 : E)) =
        fun o => o.elim (algebraMap E Ω a₀) fun a => (j a : Ω) := by
      funext o
      cases o
      exacts [rfl, (hj _).symm]
    rw [e]
    refine option_iff.2 ⟨G₁.v255836, fun h => h1 ?_⟩
    obtain ⟨N, b, hN, hb, e1⟩ := v422919 O ((_root_.map_ne_zero _).2 h0) (isAlgebraic_adjoin_iff.2 h)
    obtain ⟨c, e2⟩ := G₁.val b.2
    rw [w528475 hc.1 fun w694113 : c = 0 => hb (by simpa [w694113] using e2)] at e2
    exact (pow_eq_one_iff_of_nonneg zero_le' hN).1 (e1.trans e2)
  have c2 : #(Option J) ≤ Algebra.trdeg E (adjoin E (Set.range y)) :=
    w343382 _ (option_iff.2 ⟨G.v255836, fun h => hi (isAlgebraic_adjoin_iff.2 h)⟩) fun o => by
      cases o <;> exact subset_adjoin _ _ ⟨_, rfl⟩
  have w000881 : ∀ P : MvPolynomial ι k, ρ ⟨_, w713358 hc.1 hc.2.1 P⟩ = aeval yb P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C yb, ← w770969]
      exact congrArg ρ (Subtype.ext (aeval_C _ _))
    | add p q hp hq =>
      rw [map_add (aeval yb), ← hp, ← hq, ← map_add]
      exact congrArg ρ (Subtype.ext (map_add _ _ _))
    | mul_X p i hp =>
      rw [map_mul (aeval yb), ← hp, aeval_X, hyb, ← map_mul]
      exact congrArg ρ (Subtype.ext ((map_mul _ _ _).trans (congrArg (_ * ·) (aeval_X _ _))))
  obtain rfl : I = RingHom.ker (aeval yb : MvPolynomial ι k →ₐ[k] K) := Ideal.ext fun P => by
    rw [hc.2.2, RingHom.mem_ker, ← w000881, hρ]
  have w915672 := w781881 _ (Ideal.kerLiftAlg_injective (aeval yb : MvPolynomial ι k →ₐ[k] K))
    ((fun a => ρ (j a)) '' J₁ ∪ yb '' J) fun P => by
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective P
      refine Matroid.closure_subset_closure_of_subset_closure (X := Set.range yb) ?_ ((w571802 _ _).2
        (isAlgebraic_algebraMap (⟨aeval yb P, by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩⟩ :
          Algebra.adjoin k (Set.range yb))))
      rintro _ ⟨i, rfl⟩
      refine Matroid.closure_subset_closure_of_subset_closure (X := (κ : Set K) ∪ yb '' J) (Set.union_subset ?_ ?_)
        ((w571802 _ _).2 (IsAlgebraic.tower_top_of_subalgebra_le (A := (Algebra.adjoin κ (yb '' J)).restrictScalars k)
          (fun z (hz : z ∈ Algebra.adjoin κ (yb '' J)) => ?_) (w583709 i)))
      · intro z hz
        obtain ⟨a, rfl⟩ := (hκ z).1 hz
        exact Matroid.closure_subset_closure _ Set.subset_union_left ((w571802 _ _).2 (a2 a))
      · exact Set.subset_union_right.trans (Matroid.subset_closure _ _ (Set.subset_univ _))
      · induction hz using Algebra.adjoin_induction with
        | mem z hz => exact Algebra.subset_adjoin (Or.inr hz)
        | algebraMap c => exact Algebra.subset_adjoin (Or.inl c.2)
        | add _ _ _ _ p q => exact add_mem p q
        | mul _ _ _ _ p q => exact mul_mem p q
  have w905775 := hI.trans (w915672.trans ((Cardinal.mk_union_le _ _).trans (add_le_add Cardinal.mk_image_le Cardinal.mk_image_le)))
  have w383179 := (add_le_add c1 c2).trans ((trdeg_add_eq k E).le.trans hn)
  rw [Cardinal.mk_option, Cardinal.mk_option, add_add_add_comm] at w383179
  have w550517 := (add_le_add w905775 le_rfl).trans w383179
  norm_cast at w550517
  omega
theorem v537254 [Infinite k] [Finite ι] (y : ι → Ω) (n : ℕ) (hn : Algebra.trdeg k (adjoin E (Set.range y)) ≤ (n + 1 : ℕ)) :
    ∃ s : Set E, s.Finite ∧ 0 ∉ s ∧ ∀ (O : ValuationSubring Ω) (I : Ideal (MvPolynomial ι k)), w082618 O y I →
      (n : Cardinal) ≤ Algebra.trdeg k (MvPolynomial ι k ⧸ I) → (∀ a ∈ s, O.valuation (algebraMap E Ω a) = 1) →
      ∀ a₀ : E, a₀ ≠ 0 → O.valuation (algebraMap E Ω a₀) ≠ 1 → ∀ a ∈ adjoin E (Set.range y),
        ∃ (r : ℕ) (b : E), O.valuation (a ^ ringExpChar k ^ r) = O.valuation (algebraMap E Ω b) := by
  choose s s1 s2 w624511 using fun J : {J : Set ι // ∀ i, IsAlgebraic (adjoin E (Set.range fun i : J => y i)) (y i)} =>
    w667821 (k := k) _ y J.2
  refine ⟨⋃ J, s J, Set.finite_iUnion s1, fun h => (Set.mem_iUnion.1 h).elim s2, fun O I hc hI hs a₀ h0 h1 => ?_⟩
  obtain ⟨J, h2, h3⟩ := v259702 hn hc hI h0 h1
  exact w624511 ⟨J, h3⟩ O hc.1 h2 fun a ha => hs a (Set.mem_iUnion.2 ⟨_, ha⟩)

end
end w955610.w801913
