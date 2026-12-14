import P.M93208
import P.M13208

namespace w595962

open CategoryTheory AlgebraicGeometry w217432 v790910 w123946.v838904 Filter Topology

theorem w861777 {L R : Type} [Field L] [NumberField L] [CommRing R] (i : L →+* ℂ) (w : R →+* ℂ)
    {x : ℂ} (h : ∀ τ : RingAut ℂ, (∀ a, τ (i a) = i a) → (∀ r, τ (w r) = w r) → τ x = x) :
    ∃ (n : ℕ) (a : Fin n → L) (s : R) (r : Fin n → R), w s ≠ 0 ∧ w s * x = ∑ k, i (a k) * w (r k) := by
  let F := Subfield.closure (Set.range w)
  have m : x ∈ IntermediateField.adjoin F (Set.range i) := by
    simpa only [one_pow, pow_one, exists_const, IntermediateField.mem_toSubfield] using w242173.K.w985020 1
      (IntermediateField.adjoin F (Set.range i)).toSubfield (x := x) fun τ hτ => h τ
        (fun a => hτ _ (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩)) fun r =>
        hτ _ (IntermediateField.algebraMap_mem _ (⟨w r, Subfield.subset_closure ⟨r, rfl⟩⟩ : F))
  have alg : ∀ y ∈ Set.range i, IsAlgebraic F y := by
    rintro _ ⟨a, rfl⟩
    exact ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).algHom i.toRatAlgHom).tower_top F
  have m' : x ∈ Submodule.span F (Set.range i) := by
    have e : (Submonoid.closure (Set.range i) : Set ℂ) = Set.range i :=
      congrArg SetLike.coe (Submonoid.closure_eq (MonoidHom.mrange i))
    rw [← e, ← Algebra.adjoin_eq_span, ← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic alg]
    exact m
  let _ := w.toAlgebra
  have key : ∃ s, w s ≠ 0 ∧ w s * x ∈ Submodule.span R (Set.range i) := by
    clear m h
    have w942729 (r : R) {y : ℂ} (hy : y ∈ Submodule.span R (Set.range i)) : w r * y ∈ Submodule.span R (Set.range i) :=
      Submodule.smul_mem _ r hy
    induction m' using Submodule.span_induction with
    | mem y hy => exact ⟨1, by simp, w942729 1 (Submodule.subset_span hy)⟩
    | zero => exact ⟨1, by simp, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨s, s₀, hs⟩ := hy
      obtain ⟨s', s₀', hs'⟩ := hz
      refine ⟨s * s', by simp [s₀, s₀'], ?_⟩
      convert add_mem (w942729 s' hs) (w942729 s hs') using 1
      rw [map_mul]; ring
    | smul c y _ hy =>
      obtain ⟨s, s₀, hs⟩ := hy
      obtain ⟨a, ha, b, hb, e⟩ := Subfield.mem_closure_iff.1 c.2
      rw [show Subring.closure (Set.range w) = w.range from Subring.closure_eq w.range] at ha hb
      obtain ⟨a, rfl⟩ := ha
      obtain ⟨b, rfl⟩ := hb
      by_cases b₀ : w b = 0
      · exact ⟨1, by simp, by simp [Subfield.smul_def, ← e, b₀]⟩
      refine ⟨b * s, by simp [s₀, b₀], ?_⟩
      convert w942729 a hs using 1
      rw [map_mul, Subfield.smul_def, ← e, smul_eq_mul]
      field_simp
  obtain ⟨s, s₀, hs⟩ := key
  obtain ⟨n, r, a, e⟩ := Submodule.mem_span_set'.1 hs
  choose b hb using fun k => (a k).2
  exact ⟨n, b, s, r, s₀, e ▸ Finset.sum_congr rfl fun k _ => by rw [hb, mul_comm]; rfl⟩

variable {K : w870640} {A : w589644 K} {σ : K →+* ℂ} {g : ℕ} {U W : A.X.left.Opens}
  {t : Fin g → Γ(A.X.left, U)} {u : (Fin g → ℂ) →+ w300491 A σ}

theorem w642125 (hW : IsAffineOpen W) : Countable Γ(A.X.left, W) := by
  have := w239205.T.w610023
  have k := A.X.hom.finiteType_appLE (U := ⊤) (isAffineOpen_top _) hW le_top
  have : Countable Γ(Spec (.of K), ⊤) := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.injective.countable
  let _ := (A.X.hom.appLE ⊤ W le_top).hom.toAlgebra
  obtain ⟨n, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 k
  have : Countable (MvPolynomial (Fin n) Γ(Spec (.of K), ⊤)) := Cardinal.mk_le_aleph0_iff.1
    (MvPolynomial.cardinalMk_le_max.trans (by simp [Cardinal.natCast_lt_aleph0.le]))
  exact hp.countable

theorem w023738 {Y : Scheme.{0}} {V W : Y.Opens} (hV : IsAffineOpen V) {s : Γ(Y, V)}
    (le : Y.basicOpen s ≤ W) {ι : Type} [Finite ι] (r : ι → Γ(Y, W)) : ∃ (n : ℕ) (r' : ι → Γ(Y, V)),
      ∀ P : Spec (.of ℂ) ⟶ Y, ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s → ∀ k, ev P V (r' k) = ev P V s ^ n * ev P W (r k) := by
  have := hV.isLocalization_basicOpen s
  obtain ⟨⟨_, n, rfl⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers s)
    fun k => Y.presheaf.map (homOfLE le).op (r k)
  choose r' hr using h
  refine ⟨n, r', fun P hP k => ?_⟩
  have := congrArg (w985521 _ hP) (hr k)
  rw [Algebra.smul_def, map_mul, map_pow, map_pow, ← w362701, ← w362701, ← w362701, w417832 le hP] at this
  erw [w417832 (Y.basicOpen_le s) hP, w417832 (Y.basicOpen_le s) hP] at this
  exact this

theorem w113840 (hu : w236420 t u) {ι : Type} [Fintype ι] {c : ι → (Fin g → ℂ) → ℂ}
    (hc : ∀ k, Differentiable ℂ (c k)) (r : ι → Γ(A.X.left, W)) (hW : (W : Set A.X.left).Nonempty) {z₀ : Fin g → ℂ}
    (h : ∀ᶠ z in 𝓝 z₀, ∑ k, c k z * ev (u z).v207258 W (r k) = 0) {z : Fin g → ℂ} (hz : ⊤ ≤ (u z).v207258 ⁻¹ᵁ W) :
    ∑ k, c k z * ev (u z).v207258 W (r k) = 0 := by
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have diff {V : A.X.left.Opens} (r : ι → Γ(A.X.left, V)) : DifferentiableOn ℂ
      (fun z => ∑ k, c k z * ev (u z).v207258 V (r k)) {z | ⊤ ≤ (u z).v207258 ⁻¹ᵁ V} :=
    DifferentiableOn.fun_sum fun k _ => (hc k).differentiableOn.mul (hu.w499379 V _).2
  let Z := {x | ∀ᶠ z in 𝓝 x, ⊤ ≤ (u z).v207258 ⁻¹ᵁ W → ∑ k, c k z * ev (u z).v207258 W (r k) = 0}
  have op : IsOpen Z := isOpen_setOfPred_eventually_nhds
  have cl : IsClosed Z := by
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨V, hV, v₁, -⟩ := exists_isAffineOpen_mem_and_subset (X := A.X.left) (U := ⊤)
      (x := (u x).v207258 default) trivial
    obtain ⟨ε, ε₀, hε⟩ := Metric.isOpen_iff.1 (hu.w499379 V 0).1 x (v171196.2 v₁)
    obtain ⟨y, y₁, y₂⟩ := mem_closure_iff.1 hx _ Metric.isOpen_ball (Metric.mem_ball_self ε₀)
    obtain ⟨q, q₁, q₂⟩ := nonempty_preirreducible_inter V.2 W.2 ⟨_, v₁⟩ hW
    obtain ⟨s, s₁, s₂⟩ := hV.exists_basicOpen_le (V := W) ⟨q, q₂⟩ q₁
    obtain ⟨n, r', hr⟩ := w023738 hV s₁ r
    have e {z} (k : ⊤ ≤ (u z).v207258 ⁻¹ᵁ A.X.left.basicOpen s) : ∑ k, c k z * ev (u z).v207258 V (r' k) =
        ev (u z).v207258 V s ^ n * ∑ k, c k z * ev (u z).v207258 W (r k) := by
      simp only [hr _ k, Finset.mul_sum, mul_left_comm]
    obtain ⟨y', ⟨b₁, b₂⟩, b₃⟩ := (((w239205.T.w704945 hu ⟨q, s₂⟩ y).and_eventually
      (Metric.isOpen_ball.mem_nhds y₁)).and_eventually (Eventually.eventually_nhds y₂)).exists
    have zero := (w239205.T.w188292.w513605 Metric.isOpen_ball ((diff r').mono hε)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected b₂ (by
        filter_upwards [b₃, (hu.w499379 _ 0).1.mem_nhds b₁] with w a b
        rw [e b, a fun _ k => s₁ (b k), mul_zero, Pi.zero_apply])
    refine Eventually.mono (Metric.ball_mem_nhds x ε₀) fun v w573381 k => ?_
    refine w239205.T.w968841 (b := fun z => ev (u z).v207258 V s) (Metric.isOpen_ball.inter (hu.w499379 W 0).1)
      ((diff r).mono Set.inter_subset_right) (differentiableOn_const 0) (fun z _ => ?_) (fun z hz b => ?_) v ⟨w573381, k⟩
    · exact (w239205.T.w704945 hu ⟨q, s₂⟩ z).mono fun w hw =>
        (w584159 (fun a ha => A.X.left.basicOpen_le s (hw ha)) s).1 hw
    · exact (mul_eq_zero.1 ((e ((w584159 (hε hz.1) s).2 b)).symm.trans (zero hz.1))).resolve_left (pow_ne_zero n b)
  have all := (IsClopen.eq_univ ⟨cl, op⟩ ⟨z₀, h.mono fun _ k _ => k⟩).ge (Set.mem_univ z)
  exact Eventually.self_of_nhds all hz

theorem w427670 {K : w870640} [NumberField K] {A : w589644 K} {σ : K →+* ℂ} {g : ℕ} {U : A.X.left.Opens}
    {t : Fin g → Γ(A.X.left, U)} {u : (Fin g → ℂ) →+ w300491 A σ} (hu : w236420 t u) {L : Type} [Field L] [NumberField L]
    (i : L →+* ℂ) {p q : (Fin g → ℂ) → ℂ} (hp : Differentiable ℂ p) (hq : Differentiable ℂ q) (q₀ : q ≠ 0)
    (fixed : ∀ (τ : RingAut ℂ) z, (∀ x, τ (i x) = i x) → w756521 (τ : ℂ →+* ℂ) ≫ (u z).v207258 = (u z).v207258 →
      τ (p z / q z) = p z / q z) : ∃ (n : ℕ) (a : Fin n → L) (O : A.X.left.Opens) (s : Fin n → Γ(A.X.left, O)),
      Nonempty O ∧ ∀ z, ⊤ ≤ (u z).v207258 ⁻¹ᵁ O → p z = q z * ∑ k, i (a k) * ev (u z).v207258 O (s k) := by
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  obtain ⟨W, hW, w₁, -⟩ := exists_isAffineOpen_mem_and_subset (X := A.X.left) (U := ⊤)
    (x := (u 0).v207258 default) trivial
  have := w642125 hW
  have : Countable L := (Module.finBasis ℚ L).equivFun.injective.countable
  let D := {z | ⊤ ≤ (u z).v207258 ⁻¹ᵁ W} ∩ {z | q z ≠ 0}
  have hD : IsOpen D := (hu.w499379 W 0).1.inter (isOpen_ne_fun hq.continuous continuous_const)
  let ι := Σ n : ℕ, (Fin n → L) × (Option (Fin n) → Γ(A.X.left, W))
  let c (κ : ι) (k : Option (Fin κ.1)) (z : Fin g → ℂ) : ℂ := k.elim (-p z) fun k => q z * i (κ.2.1 k)
  have hc (κ k) : Differentiable ℂ (c κ k) := by
    cases k
    exacts [hp.neg, hq.mul_const _]
  let F (κ : ι) (z : Fin g → ℂ) : ℂ := ∑ k, c κ k z * ev (u z).v207258 W (κ.2.2 k)
  have dense := dense_iUnion_interior_of_closed (f := fun κ : ι => {z | z ∈ D → κ.2.2 none ≠ 0 ∧ F κ z = 0})
    (fun κ => by
      rw [← isOpen_compl_iff]
      by_cases s₀ : κ.2.2 none = 0
      · simpa [s₀, Set.compl_ofPred] using hD
      · have : ContinuousOn (F κ) D := (DifferentiableOn.fun_sum fun k _ =>
          (hc κ k).differentiableOn.mul (hu.w499379 W _).2).continuousOn.mono Set.inter_subset_left
        convert this.isOpen_inter_preimage hD (isOpen_compl_singleton (x := 0)) using 1
        ext z
        simp [s₀])
    (Set.eq_univ_of_forall fun z => Set.mem_iUnion.2 (by
      by_cases hz : z ∈ D
      swap
      · exact ⟨⟨0, default, 0⟩, fun k => (hz k).elim⟩
      obtain ⟨n, a, s, r, s₀, e⟩ := w861777 i (w985521 _ hz.1).hom (x := p z / q z) fun τ h₁ h₂ =>
        fixed τ z h₁ (by
          rw [← v236714 hW hz.1, ← Category.assoc, ← Spec.map_comp]
          congr 2
          exact CommRingCat.hom_ext (RingHom.ext h₂))
      refine ⟨⟨n, a, fun k => k.elim s r⟩, fun _ => ⟨fun k => s₀ (by rw [show s = 0 from k, map_zero]), ?_⟩⟩
      simp only [F, c, Fintype.sum_option, Option.elim, w362701 hz.1, mul_assoc, ← Finset.mul_sum]
      erw [← e]
      have : q z ≠ 0 := hz.2
      field_simp
      ring))
  obtain ⟨z₁, hz₁⟩ := Function.ne_iff.1 q₀
  obtain ⟨z₀, d, m⟩ := dense.inter_open_nonempty D hD ((w239205.T.w704945 hu ⟨_, w₁⟩ z₁).and_eventually
    (hq.continuous.continuousAt.eventually_ne hz₁)).exists
  obtain ⟨κ, m⟩ := Set.mem_iUnion.1 m
  have all {z} := w113840 hu (hc κ) κ.2.2 ⟨_, w₁⟩ (z₀ := z₀) (z := z) (by
    filter_upwards [mem_interior_iff_mem_nhds.1 m, hD.mem_nhds d] with z a b using (a b).2)
  obtain ⟨n, a, r⟩ := κ
  have s₀ : r none ≠ 0 := (interior_subset m d).1
  have := hW.isLocalization_basicOpen (r none)
  refine ⟨n, a, A.X.left.basicOpen (r none), fun k => IsLocalization.mk' _ (r (some k))
    (⟨_, Submonoid.mem_powers _⟩ : Submonoid.powers (r none)), ?_, fun z hz => ?_⟩
  · exact ((TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 (mt (basicOpen_eq_bot_iff _).1 s₀)).to_subtype
  have hz' : ⊤ ≤ (u z).v207258 ⁻¹ᵁ W := fun x k => A.X.left.basicOpen_le _ (hz k)
  have e (k) := congrArg (w985521 _ hz) (IsLocalization.mk'_spec Γ(A.X.left, A.X.left.basicOpen (r none)) (r (some k))
    (⟨_, Submonoid.mem_powers _⟩ : Submonoid.powers (r none)))
  have e' (k) : ev (u z).v207258 W (r (some k)) = ev (u z).v207258 _ (IsLocalization.mk' _ (r (some k))
      (⟨_, Submonoid.mem_powers _⟩ : Submonoid.powers (r none)) : Γ(A.X.left, A.X.left.basicOpen (r none))) *
      ev (u z).v207258 W (r none) := by
    have := e k
    rw [map_mul, ← w362701, ← w362701, ← w362701] at this
    erw [w417832 (A.X.left.basicOpen_le _) hz, w417832 (A.X.left.basicOpen_le _) hz] at this
    exact this.symm
  have := all hz'
  simp only [c, Fintype.sum_option, Option.elim, e', ← mul_assoc, ← Finset.sum_mul, ← add_mul] at this
  rw [Finset.mul_sum]
  simp only [← mul_assoc]
  exact neg_add_eq_zero.1 ((mul_eq_zero.1 this).resolve_right ((w584159 hz' _).1 hz))

end w595962
