import P.M18501
import P.M20880
import P.M26732

namespace v790910

open CategoryTheory AlgebraicGeometry NumberField w217432
namespace w043384

section Algebra
variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω]

theorem w109203 {S : Subalgebra k Ω} (h : S.FG) : Nonempty (S →ₐ[k] k) := by
  have := (Subalgebra.fg_iff_finiteType S).1 h
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let _ := Ideal.Quotient.field m
  have : Module.Finite k (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId k (S ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)⟩

theorem w219031 {S : Subalgebra k Ω} (h : S.FG) {x : S} (hx : x ≠ 0) :
    ∃ s : S →ₐ[k] k, s x ≠ 0 := by
  classical
  obtain ⟨T, hT⟩ := h
  have le : S ≤ Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω) :=
    hT ▸ Algebra.adjoin_mono (by simp)
  obtain ⟨s⟩ := w109203 (S := Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω)) ⟨_, rfl⟩
  refine ⟨s.comp (Subalgebra.inclusion le), fun e => one_ne_zero (α := k) ?_⟩
  have w456038 : Subalgebra.inclusion le x * ⟨(x : Ω)⁻¹, Algebra.subset_adjoin (by simp)⟩ = 1 :=
    Subtype.ext (mul_inv_cancel₀ fun z => hx (Subtype.ext z))
  rw [← map_one s, ← w456038, map_mul]
  exact mul_eq_zero_of_left e _

theorem w754039 {S : Subalgebra k Ω} (h : S.FG) {x : S}
    (hf : (Set.range fun s : S →ₐ[k] k => s x).Finite) : ∃ c, algebraMap k S c = x := by
  have z : ∏ c ∈ hf.toFinset, (x - algebraMap k S c) = 0 := by
    by_contra z
    obtain ⟨s, hs⟩ := w219031 h z
    apply hs
    rw [map_prod]
    exact Finset.prod_eq_zero (hf.mem_toFinset.2 ⟨s, rfl⟩) (by simp)
  obtain ⟨c, -, e⟩ := Finset.prod_eq_zero_iff.1 z
  exact ⟨c, (sub_eq_zero.1 e).symm⟩

end Algebra

variable {K : w870640} {X : w589644 K}

theorem v708928 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {i : K →+* R} {j : K →+* S}
    {l : K →+* T} (φ : R →+* S) (ψ : S →+* T) (h : φ.comp i = j) (h' : ψ.comp j = l)
    {χ : R →+* T} (e : ψ.comp φ = χ) (h'' : χ.comp i = l) (P : w300491 X i) :
    w300491.map X ψ h' (w300491.map X φ h P) = w300491.map X χ h'' P := by
  apply w300491.ext
  rw [w415653, w415653, w415653, ← Category.assoc, v739701.w463656, e]

theorem v776495 {R : Type} [CommRing R] {i : K →+* R} (h) (P : w300491 X i) :
    w300491.map X (RingHom.id R) h P = P := by
  apply w300491.ext
  rw [w415653]
  simp [w756521]

theorem v748150 {R S : Type} [CommRing R] [IsDomain R] [CommRing S] {i : K →+* R} {j : K →+* S}
    {φ : R →+* S} (hφ : Function.Injective φ) (h : φ.comp i = j) :
    Function.Injective (w300491.map X φ h) := by
  intro P Q e
  have : IsDominant (w756521 φ) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot φ).1 hφ]; exact bot_le)⟩
  exact w300491.ext (ext_of_isDominant_of_isSeparated X.X.hom
    ((v739701.w866809 P).trans (v739701.w866809 Q).symm) (w756521 φ) (congrArg w300491.v207258 e))

variable {Ω : Type} [Field Ω] [Algebra w340002 Ω]

noncomputable abbrev v383748 (K : w870640) (R : Type) [CommRing R] [Algebra w340002 R] : K →+* R :=
  (algebraMap w340002 R).comp (algebraMap K w340002)

theorem w981110 {R S : Type} [CommRing R] [CommRing S] [Algebra w340002 R] [Algebra w340002 S]
    (s : R →ₐ[w340002] S) : (s : R →+* S).comp (v383748 K R) = v383748 K S :=
  RingHom.ext fun _ => s.commutes _

theorem w946033 (Q : w300491 X (v383748 K Ω)) : ∃ (S : Subalgebra w340002 Ω) (_ : S.FG) (Q' : w300491 X (v383748 K S)),
    w300491.map X (S.val : S →+* Ω) (w981110 _) Q' = Q ∧
    ((Set.range fun s : S →ₐ[w340002] w340002 => w300491.map X (s : S →+* w340002) (w981110 s) Q').Finite →
      ∃ P : w207321 X, w300491.map X (algebraMap w340002 Ω) rfl P = Q) := by
  classical
  obtain ⟨x⟩ : Nonempty (Spec (.of Ω)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (Q.v207258 x))
  have hr : Set.range Q.v207258 ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j Q.v207258 hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ X.X.hom)
  have e : Spec.map a ≫ j = Q.v207258 := by rw [ha, IsOpenImmersion.lift_fac]
  have hft : b.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
    infer_instance
  have hab : b ≫ a = CommRingCat.ofHom (v383748 K Ω) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact v739701.w866809 Q
  have hab' : ∀ y : K, a (b y) = algebraMap w340002 Ω y := fun y =>
    congrArg (fun f : CommRingCat.of K ⟶ .of Ω => f y) hab
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  let S := Algebra.adjoin w340002 (↑(T.image a) : Set Ω)
  have mem : ∀ z, a.hom z ∈ S := fun z => by
    have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
    induction hz using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin (Finset.mem_image_of_mem _ hy)
    | algebraMap y => exact (hab' y).symm ▸ S.algebraMap_mem _
    | add y y' _ _ h h' => rw [map_add]; exact add_mem h h'
    | mul y y' _ _ h h' => rw [map_mul]; exact mul_mem h h'
  have pt : ∀ {R' : Type} [CommRing R'] {i : K →+* R'} (c : R →+* R'), c.comp b.hom = i →
      ∃ P : w300491 X i, P.v207258 = w756521 c ≫ j := by
    intro R' _ i c hc
    refine ⟨Additive.ofMul (Over.homMk (w756521 c ≫ j) ?_), rfl⟩
    change (w756521 c ≫ j) ≫ X.X.hom = w756521 i
    rw [Category.assoc, ← hb, ← hc, ← v739701.w463656]
    rfl
  obtain ⟨Q', hQ'⟩ := pt (i := v383748 K S) (a.hom.codRestrict S mem)
    (RingHom.ext fun y => Subtype.ext (hab' y))
  refine ⟨S, ⟨_, rfl⟩, Q', w300491.ext ?_, fun hf => ?_⟩
  · rw [w415653, hQ', ← Category.assoc, v739701.w463656, ← e]
    rfl
  · have mor : ∀ s : S →ₐ[w340002] w340002, (w300491.map X (s : S →+* w340002) (w981110 s) Q').v207258 =
        w756521 ((s : S →+* w340002).comp (a.hom.codRestrict S mem)) ≫ j := fun s => by
      rw [w415653, hQ', ← Category.assoc, v739701.w463656]
    have k : ∀ z, ∃ c, algebraMap w340002 S c = ⟨a.hom z, mem z⟩ := fun z => by
      refine w754039 ⟨_, rfl⟩ ?_
      obtain ⟨u, hu⟩ := (Function.factorsThrough_iff
        (f := fun s : S →ₐ[w340002] w340002 => w300491.map X (s : S →+* w340002) (w981110 s) Q')
        fun s : S →ₐ[w340002] w340002 => s ⟨a.hom z, mem z⟩).1 fun s s' h => by
          have h' := congrArg w300491.v207258 h
          rw [mor, mor, cancel_mono] at h'
          exact congrArg (fun f : R ⟶ .of w340002 => f z) (Spec.map_injective h')
      rw [hu, Set.range_comp]
      exact hf.image u
    obtain ⟨s⟩ := w109203 (S := S) ⟨_, rfl⟩
    refine ⟨w300491.map X (s : S →+* w340002) (w981110 s) Q', w300491.ext ?_⟩
    rw [w415653]
    refine (congrArg _ (mor s)).trans ?_
    rw [← Category.assoc, v739701.w463656, ← e]
    congr 2
    ext z
    obtain ⟨c, hc⟩ := k z
    change algebraMap w340002 Ω (s ⟨a.hom z, mem z⟩) = a.hom z
    rw [← hc, s.commutes]
    exact congrArg Subtype.val hc

theorem v478784 {n : ℕ} {P : w207321 X} {Q : w300491 X (v383748 K Ω)}
    (h : n • Q = w300491.map X (algebraMap w340002 Ω) rfl P) : ∃ Q₀ : w207321 X, n • Q₀ = P := by
  obtain ⟨S, hS, Q', e, -⟩ := w946033 Q
  obtain ⟨s⟩ := w109203 hS
  have k : n • Q' = w300491.map X (algebraMap w340002 S) rfl P := by
    apply v748150 (φ := (S.val : S →+* Ω)) Subtype.val_injective (w981110 _)
    rw [map_nsmul, e, h, v708928 _ _ _ _ (χ := algebraMap w340002 Ω) rfl]
  refine ⟨w300491.map X (s : S →+* w340002) (w981110 s) Q', ?_⟩
  have := congrArg (w300491.map X (s : S →+* w340002) (w981110 s)) k
  rw [map_nsmul] at this
  exact this.trans ((v708928 _ (s : S →+* w340002) _ _ (χ := RingHom.id w340002) (RingHom.ext s.commutes)
    rfl P).trans (v776495 _ P))

theorem w199536 {n : ℕ} (hf : Finite (nsmulAddMonoidHom (α := w207321 X) n).ker) :
    Nat.card (nsmulAddMonoidHom (α := w207321 X) n).ker =
      Nat.card (nsmulAddMonoidHom (α := w300491 X (v383748 K Ω)) n).ker := by
  refine Nat.card_eq_of_bijective (fun P => ⟨w300491.map X (algebraMap w340002 Ω) rfl P.1, ?_⟩)
    ⟨fun P Q e => Subtype.ext (w350878 X _ rfl (congrArg Subtype.val e)), fun Q => ?_⟩
  · show n • w300491.map X (algebraMap w340002 Ω) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]
  · obtain ⟨S, hS, Q', e, h⟩ := w946033 Q.1
    have k : n • Q' = 0 := by
      apply v748150 (φ := (S.val : S →+* Ω)) Subtype.val_injective (w981110 _)
      rw [map_nsmul, e, map_zero]
      exact Q.2
    obtain ⟨P, hP⟩ := h ((Set.toFinite ((nsmulAddMonoidHom (α := w207321 X) n).ker : Set (w207321 X))).subset
      (by
        rintro _ ⟨s, rfl⟩
        exact (map_nsmul (w300491.map X (s : S →+* w340002) (w981110 s)) n Q').symm.trans (by rw [k, map_zero])))
    refine ⟨⟨P, w350878 X (algebraMap w340002 Ω) rfl ?_⟩, Subtype.ext hP⟩
    show w300491.map X _ rfl (n • P) = _
    rw [map_nsmul, hP, map_zero]
    exact Q.2

theorem w080844 {I G : Type} [Fintype I] [AddCommGroup G] {u : (I → ℂ) →+ G}
    (hs : Function.Surjective u) (h1 : DiscreteTopology u.ker)
    (h2 : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective (nsmulAddMonoidHom (α := G) n) ∧
      Nat.card (nsmulAddMonoidHom (α := G) n).ker = n ^ (2 * Fintype.card I) := by
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have d : ∀ z : I → ℂ, n • ((n : ℂ)⁻¹ • z) = z := fun z => by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ n0]
  have d' : ∀ z : I → ℂ, (n : ℂ)⁻¹ • (n • z) = z := fun z => by
    rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ n0]
  refine ⟨fun P => ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := hs P
    exact ⟨u ((n : ℂ)⁻¹ • z), (map_nsmul u n _).symm.trans (congrArg u (d z))⟩
  have : DiscreteTopology u.ker.toIntSubmodule := h1
  have : IsZLattice ℝ u.ker.toIntSubmodule := ⟨h2⟩
  have := ZLattice.module_finite ℝ u.ker.toIntSubmodule
  have := ZLattice.module_free ℝ u.ker.toIntSubmodule
  let f : u.ker.toIntSubmodule →+ G :=
    AddMonoidHom.mk' (fun z => u ((n : ℂ)⁻¹ • z.1)) fun z z' => by
      rw [← map_add, ← smul_add]; rfl
  have e1 : f.range = (nsmulAddMonoidHom (α := G) n).ker := by
    ext P
    constructor
    · rintro ⟨z, rfl⟩
      exact ((map_nsmul u n _).symm.trans (congrArg u (d z.1))).trans z.2
    · intro hP
      obtain ⟨z, rfl⟩ := hs P
      exact ⟨⟨n • z, (map_nsmul u n z).trans hP⟩, congrArg u (d' z)⟩
  have e2 : f.ker = (nsmulAddMonoidHom (α := u.ker.toIntSubmodule) n).range := by
    ext z
    constructor
    · exact fun hz => ⟨⟨_, hz⟩, Subtype.ext (d z.1)⟩
    · rintro ⟨y, rfl⟩
      exact (congrArg u (d' y.1)).trans y.2
  rw [← e1, ← AddSubgroup.index_ker, e2, AddSubgroup.index_range_nsmul, ZLattice.rank ℝ]
  simp [Module.finrank_pi_fintype, mul_comm]

end w043384

theorem w450371 (h₁ : w822407) (h₂ : w971377) : v937299 := by
  intro K X n hn
  obtain ⟨e⟩ := w513030
  let _ := e.toAlgebra
  obtain ⟨c⟩ := h₁ K X
  obtain ⟨u, hu⟩ := c.exp (w043384.v383748 K ℂ)
  obtain ⟨w456038, w475049⟩ := h₂ K X c.U c.t _ u hu
  obtain ⟨s, k⟩ := w043384.w080844 hu.surj w456038 w475049 hn
  rw [Fintype.card_fin] at k
  have : Finite (nsmulAddMonoidHom (α := w300491 X (w043384.v383748 K ℂ)) n).ker :=
    Nat.finite_of_card_ne_zero (k ▸ pow_ne_zero _ hn)
  refine ⟨fun P => ?_, (w043384.w199536 ?_).trans k⟩
  · obtain ⟨Q, hQ⟩ := s (w300491.map X (algebraMap w340002 ℂ) rfl P)
    exact w043384.v478784 hQ
  · refine Finite.of_injective (β := (nsmulAddMonoidHom (α := w300491 X (w043384.v383748 K ℂ)) n).ker)
      (fun P => ⟨w300491.map X (algebraMap w340002 ℂ) rfl P.1, ?_⟩)
      fun P Q e => Subtype.ext (w350878 X _ rfl (congrArg Subtype.val e))
    show n • w300491.map X (algebraMap w340002 ℂ) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]

theorem w491231 (h : v937299) : w045149 := by
  intro K X Ω _ _ i n hn
  have : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K w340002 := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  obtain ⟨e, rfl⟩ : ∃ e : w340002 →+* Ω, e.comp (algebraMap K w340002) = i := by
    let _ := i.toAlgebra
    let e : w340002 →ₐ[K] Ω := IsAlgClosed.lift
    exact ⟨e, RingHom.ext e.commutes⟩
  let _ := e.toAlgebra
  have k := (h K X n hn).2
  exact (w043384.w199536 (Ω := Ω) (Nat.finite_of_card_ne_zero (k ▸ pow_ne_zero _ hn))).symm.trans k

end v790910
