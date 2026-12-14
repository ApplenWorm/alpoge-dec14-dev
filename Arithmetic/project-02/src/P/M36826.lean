import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.GroupTheory.IndexNSmul
import P.M84228

section
open w403962.v227629
namespace w403962.w864268

open CategoryTheory AlgebraicGeometry NumberField
variable {K F M : w982096}

theorem w792479 {K R R' : Type} [Field K] [CommRing R] [CommRing R'] (A : w667230 K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') (P : w765524 A i) :
    (w765524.w560990 A ψ h P).v036027 = w894328 ψ ≫ P.v036027 := rfl

theorem w973172 {K R R' : Type} [Field K] [Field R] [Field R'] (A : w667230 K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    Function.Injective (w765524.w560990 A ψ h) := by
  intro P Q e
  have : Flat (w894328 ψ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := ψ.toAlgebra
    exact (inferInstance : Module.Flat R R')
  have : Surjective (w894328 ψ) := ⟨fun x => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have := Flat.epi_of_flat_of_surjective (w894328 ψ)
  exact w765524.ext ((cancel_epi (w894328 ψ)).mp (congrArg w765524.v036027 e))

theorem w653375 (h : w045149) {A : w667230 K} {σ : K →+* ℂ}
    {e : w456366 →+* ℂ}
    (he : e.comp (algebraMap K w456366) = σ) {n : ℕ} (hn : n ≠ 0) {P : w765524 A σ}
      (hP : n • P = 0) :
    ∃ Q : w316265 A, w765524.w560990 A e he Q = P := by
  let f : (nsmulAddMonoidHom (α := w316265 A) n).ker →
    (nsmulAddMonoidHom (α := w765524 A σ) n).ker :=
    fun Q => ⟨w765524.w560990 A e he Q.1, by
      show n • w765524.w560990 A e he Q.1 = 0
      rw [← map_nsmul, show n • Q.1 = 0 from Q.2, map_zero]⟩
  have h1 := h K A ℂ σ n hn
  have h2 := h K A w456366 (algebraMap K w456366) n hn
  have : Finite (nsmulAddMonoidHom (α := w765524 A σ) n).ker :=
    Nat.finite_of_card_ne_zero (by rw [h1]; positivity)
  have hf : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨fun a b hab => Subtype.ext (w973172 A e he (congrArg Subtype.val hab)),
      h2.trans h1.symm⟩
  obtain ⟨Q, hQ⟩ := hf.2 ⟨P, hP⟩
  exact ⟨Q.1, congrArg Subtype.val hQ⟩

theorem w858084 : Nonempty (w456366 →+* ℂ) := by
  have : Algebra.IsAlgebraic ℚ w456366 := AlgebraicClosure.isAlgebraic ℚ
  exact ⟨(IsAlgClosed.lift : w456366 →ₐ[ℚ] ℂ)⟩

theorem w188045 [NumberField K] {z : w456366} (h : ∀ g : w558530 K,
    g.1 z = z) : z ∈ K := by
  have := w576425 K
  have h1 : z ∈ (⊥ : IntermediateField K w456366) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.fixingSubgroup_bot]
    intro g
    exact h ⟨g.1.toRingEquiv, fun z hz => g.1.commutes ⟨z, hz⟩⟩
  obtain ⟨y, rfl⟩ := h1
  exact y.2

end w403962.w864268

end

section
open w403962.v227629
namespace w403962.w864268

open CategoryTheory AlgebraicGeometry NumberField
section
section Algebra
variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω]

theorem w561296 {S : Subalgebra k Ω} (h : S.FG) : Nonempty (S →ₐ[k] k) := by
  have := (Subalgebra.fg_iff_finiteType S).1 h
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let _ := Ideal.Quotient.field m
  have : Module.Finite k (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId k (S ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)⟩

theorem w213171 {S : Subalgebra k Ω} (h : S.FG) {x : S} (hx : x ≠ 0) :
    ∃ s : S →ₐ[k] k, s x ≠ 0 := by
  classical
  obtain ⟨T, hT⟩ := h
  have le : S ≤ Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω) :=
    hT ▸ Algebra.adjoin_mono (by simp)
  obtain ⟨s⟩ :=
    w561296 (S := Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω)) ⟨_, rfl⟩
  refine ⟨s.comp (Subalgebra.inclusion le), fun e => one_ne_zero (α := k) ?_⟩
  have w456038 : Subalgebra.inclusion le x * ⟨(x : Ω)⁻¹, Algebra.subset_adjoin (by simp)⟩ = 1 :=
    Subtype.ext (mul_inv_cancel₀ fun z => hx (Subtype.ext z))
  rw [← map_one s, ← w456038, map_mul]
  exact mul_eq_zero_of_left e _

theorem w806613 {S : Subalgebra k Ω} (h : S.FG) {x : S}
    (hf : (Set.range fun s : S →ₐ[k] k => s x).Finite) : ∃ c, algebraMap k S c = x := by
  have z : ∏ c ∈ hf.toFinset, (x - algebraMap k S c) = 0 := by
    by_contra z
    obtain ⟨s, hs⟩ := w213171 h z
    apply hs
    rw [map_prod]
    exact Finset.prod_eq_zero (hf.mem_toFinset.2 ⟨s, rfl⟩) (by simp)
  obtain ⟨c, -, e⟩ := Finset.prod_eq_zero_iff.1 z
  exact ⟨c, (sub_eq_zero.1 e).symm⟩

end Algebra

variable {K : w982096} {X : w667230 K}

theorem w906631 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {i : K →+* R}
    {j : K →+* S}
    {l : K →+* T} (φ : R →+* S) (ψ : S →+* T) (h : φ.comp i = j) (h' : ψ.comp j = l)
    {χ : R →+* T} (e : ψ.comp φ = χ) (h'' : χ.comp i = l) (P : w765524 X i) :
    w765524.w560990 X ψ h' (w765524.w560990 X φ h P) = w765524.w560990 X χ h'' P := by
  apply w765524.ext
  rw [w792479, w792479, w792479, ← Category.assoc,
    w261056, e]

theorem w069887 {R : Type} [CommRing R] {i : K →+* R} (h) (P : w765524 X i) :
    w765524.w560990 X (RingHom.id R) h P = P := by
  apply w765524.ext
  rw [w792479]
  simp [w894328]

theorem w599916 {R S : Type} [CommRing R] [IsDomain R] [CommRing S]
    {i : K →+* R} {j : K →+* S}
    {φ : R →+* S} (hφ : Function.Injective φ) (h : φ.comp i = j) :
    Function.Injective (w765524.w560990 X φ h) := by
  intro P Q e
  have : IsDominant (w894328 φ) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot φ).1 hφ]; exact bot_le)⟩
  exact w765524.ext (ext_of_isDominant_of_isSeparated X.X.hom
    ((w009796 P).trans (w009796 Q).symm) (w894328 φ)
      (congrArg w765524.v036027 e))

variable {Ω : Type} [Field Ω] [Algebra w456366 Ω]

noncomputable abbrev w444382 (K : w982096) (R : Type) [CommRing R]
    [Algebra w456366 R] : K →+* R :=
  (algebraMap w456366 R).comp (algebraMap K w456366)

theorem w155946 {R S : Type} [CommRing R] [CommRing S] [Algebra w456366 R]
    [Algebra w456366 S]
    (s : R →ₐ[w456366] S) : (s : R →+* S).comp (w444382 K R) = w444382 K S :=
  RingHom.ext fun _ => s.commutes _

theorem w976656 (Q : w765524 X (w444382 K Ω)) :
    ∃ (S : Subalgebra w456366 Ω) (_ : S.FG) (Q' : w765524 X (w444382 K S)),
    w765524.w560990 X (S.val : S →+* Ω) (w155946 _) Q' = Q ∧
    ((Set.range fun s : S →ₐ[w456366] w456366 =>
      w765524.w560990 X (s : S →+* w456366) (w155946 s) Q').Finite →
      ∃ P : w316265 X, w765524.w560990 X (algebraMap w456366 Ω) rfl P = Q) := by
  classical
  obtain ⟨x⟩ : Nonempty (Spec (.of Ω)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (Q.v036027 x))
  have hr : Set.range Q.v036027 ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j Q.v036027 hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ X.X.hom)
  have e : Spec.map a ≫ j = Q.v036027 := by rw [ha, IsOpenImmersion.lift_fac]
  have hft : b.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
    infer_instance
  have hab : b ≫ a = CommRingCat.ofHom (w444382 K Ω) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact w009796 Q
  have hab' : ∀ y : K, a (b y) = algebraMap w456366 Ω y := fun y =>
    congrArg (fun f : CommRingCat.of K ⟶ .of Ω => f y) hab
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  let S := Algebra.adjoin w456366 (↑(T.image a) : Set Ω)
  have mem : ∀ z, a.hom z ∈ S := fun z => by
    have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
    induction hz using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin (Finset.mem_image_of_mem _ hy)
    | algebraMap y => exact (hab' y).symm ▸ S.algebraMap_mem _
    | add y y' _ _ h h' => rw [map_add]; exact add_mem h h'
    | mul y y' _ _ h h' => rw [map_mul]; exact mul_mem h h'
  have pt : ∀ {R' : Type} [CommRing R'] {i : K →+* R'} (c : R →+* R'), c.comp b.hom = i →
      ∃ P : w765524 X i, P.v036027 = w894328 c ≫ j := by
    intro R' _ i c hc
    refine ⟨Additive.ofMul (Over.homMk (w894328 c ≫ j) ?_), rfl⟩
    change (w894328 c ≫ j) ≫ X.X.hom = w894328 i
    rw [Category.assoc, ← hb, ← hc, ← w261056]
    rfl
  obtain ⟨Q', hQ'⟩ := pt (i := w444382 K S) (a.hom.codRestrict S mem)
    (RingHom.ext fun y => Subtype.ext (hab' y))
  refine ⟨S, ⟨_, rfl⟩, Q', w765524.ext ?_, fun hf => ?_⟩
  · rw [w792479, hQ', ← Category.assoc, w261056, ← e]
    rfl
  · have mor : ∀ s : S →ₐ[w456366] w456366,
      (w765524.w560990 X (s : S →+* w456366) (w155946 s) Q').v036027 =
        w894328 ((s : S →+* w456366).comp (a.hom.codRestrict S mem)) ≫ j := fun s => by
      rw [w792479, hQ', ← Category.assoc, w261056]
    have k : ∀ z, ∃ c, algebraMap w456366 S c = ⟨a.hom z, mem z⟩ := fun z => by
      refine w806613 ⟨_, rfl⟩ ?_
      obtain ⟨u, hu⟩ := (Function.factorsThrough_iff
        (f := fun s : S →ₐ[w456366] w456366 =>
          w765524.w560990 X (s : S →+* w456366) (w155946 s) Q')
        fun s : S →ₐ[w456366] w456366 => s ⟨a.hom z, mem z⟩).1 fun s s' h => by
          have h' := congrArg w765524.v036027 h
          rw [mor, mor, cancel_mono] at h'
          exact congrArg (fun f : R ⟶ .of w456366 => f z) (Spec.map_injective h')
      rw [hu, Set.range_comp]
      exact hf.image u
    obtain ⟨s⟩ := w561296 (S := S) ⟨_, rfl⟩
    refine ⟨w765524.w560990 X (s : S →+* w456366) (w155946 s) Q',
      w765524.ext ?_⟩
    rw [w792479]
    refine (congrArg _ (mor s)).trans ?_
    rw [← Category.assoc, w261056, ← e]
    congr 2
    ext z
    obtain ⟨c, hc⟩ := k z
    change algebraMap w456366 Ω (s ⟨a.hom z, mem z⟩) = a.hom z
    rw [← hc, s.commutes]
    exact congrArg Subtype.val hc

theorem w298589 {n : ℕ} {P : w316265 X}
    {Q : w765524 X (w444382 K Ω)}
    (h : n • Q = w765524.w560990 X (algebraMap w456366 Ω) rfl P) :
      ∃ Q₀ : w316265 X, n • Q₀ = P := by
  obtain ⟨S, hS, Q', e, -⟩ := w976656 Q
  obtain ⟨s⟩ := w561296 hS
  have k : n • Q' = w765524.w560990 X (algebraMap w456366 S) rfl P := by
    apply w599916 (φ := (S.val : S →+* Ω)) Subtype.val_injective
      (w155946 _)
    rw [map_nsmul, e, h, w906631 _ _ _ _ (χ := algebraMap w456366 Ω) rfl]
  refine ⟨w765524.w560990 X (s : S →+* w456366) (w155946 s) Q', ?_⟩
  have := congrArg (w765524.w560990 X (s : S →+* w456366) (w155946 s)) k
  rw [map_nsmul] at this
  exact this.trans ((w906631 _ (s : S →+* w456366) _ _ (χ := RingHom.id w456366)
    (RingHom.ext s.commutes)
    rfl P).trans (w069887 _ P))

theorem w491036 {n : ℕ}
    (hf : Finite (nsmulAddMonoidHom (α := w316265 X) n).ker) :
    Nat.card (nsmulAddMonoidHom (α := w316265 X) n).ker =
      Nat.card (nsmulAddMonoidHom (α := w765524 X (w444382 K Ω)) n).ker := by
  refine Nat.card_eq_of_bijective (fun P =>
    ⟨w765524.w560990 X (algebraMap w456366 Ω) rfl P.1, ?_⟩)
    ⟨fun P Q e => Subtype.ext (w973172 X _ rfl (congrArg Subtype.val e)),
      fun Q => ?_⟩
  · show n • w765524.w560990 X (algebraMap w456366 Ω) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]
  · obtain ⟨S, hS, Q', e, h⟩ := w976656 Q.1
    have k : n • Q' = 0 := by
      apply w599916 (φ := (S.val : S →+* Ω)) Subtype.val_injective
        (w155946 _)
      rw [map_nsmul, e, map_zero]
      exact Q.2
    obtain ⟨P, hP⟩ :=
      h ((Set.toFinite ((nsmulAddMonoidHom (α := w316265 X) n).ker : Set
      (w316265 X))).subset
      (by
        rintro _ ⟨s, rfl⟩
        exact (map_nsmul (w765524.w560990 X (s : S →+* w456366) (w155946 s))
          n Q').symm.trans (by rw [k, map_zero])))
    refine ⟨⟨P, w973172 X (algebraMap w456366 Ω) rfl ?_⟩, Subtype.ext hP⟩
    show w765524.w560990 X _ rfl (n • P) = _
    rw [map_nsmul, hP, map_zero]
    exact Q.2

theorem w236068 {I G : Type} [Fintype I] [AddCommGroup G] {u : (I →
    ℂ) →+ G}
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

end

theorem w945707 (h₁ : w661184) (h₂ : w913726) :
    w711530 := by
  intro K X n hn
  obtain ⟨e⟩ := w858084
  let _ := e.toAlgebra
  obtain ⟨c⟩ := h₁ K X
  obtain ⟨u, hu⟩ := c.exp (w444382 K ℂ)
  obtain ⟨w456038, w475049⟩ := h₂ K X c.U c.t _ u hu
  obtain ⟨s, k⟩ := w236068 hu.surj w456038 w475049 hn
  rw [Fintype.card_fin] at k
  have : Finite (nsmulAddMonoidHom (α := w765524 X (w444382 K ℂ)) n).ker :=
    Nat.finite_of_card_ne_zero (k ▸ pow_ne_zero _ hn)
  refine ⟨fun P => ?_, (w491036 ?_).trans k⟩
  · obtain ⟨Q, hQ⟩ := s (w765524.w560990 X (algebraMap w456366 ℂ) rfl P)
    exact w298589 hQ
  · refine Finite.of_injective
      (β := (nsmulAddMonoidHom (α := w765524 X (w444382 K ℂ)) n).ker)
      (fun P => ⟨w765524.w560990 X (algebraMap w456366 ℂ) rfl P.1, ?_⟩)
      fun P Q e => Subtype.ext (w973172 X _ rfl (congrArg Subtype.val e))
    show n • w765524.w560990 X (algebraMap w456366 ℂ) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]

theorem w358375 (h : w711530) : w045149 := by
  intro K X Ω _ _ i n hn
  have : Algebra.IsAlgebraic ℚ w456366 := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K w456366 := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  obtain ⟨e, rfl⟩ : ∃ e : w456366 →+* Ω, e.comp (algebraMap K w456366) = i := by
    let _ := i.toAlgebra
    let e : w456366 →ₐ[K] Ω := IsAlgClosed.lift
    exact ⟨e, RingHom.ext e.commutes⟩
  let _ := e.toAlgebra
  have k := (h K X n hn).2
  exact (w491036 (Ω := Ω) (Nat.finite_of_card_ne_zero
    (k ▸ pow_ne_zero _ hn))).symm.trans k

end w403962.w864268

end
