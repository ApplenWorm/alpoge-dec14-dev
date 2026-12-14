import P.M97261
import P.M80337
import P.M03451
import P.M18501

namespace v790910.w561542

open w217432 CategoryTheory AlgebraicGeometry Limits
open scoped TensorProduct
variable {K : w870640} {A B : w589644 K}

theorem w630192 (g : v419327 K) :
    w756521 (g.1 : w340002 →+* w340002) ≫ w756521 (algebraMap K w340002) = w756521 (algebraMap K w340002) := by
  rw [v739701.w463656, w815726]

noncomputable def hat (A : w589644 K) (g : v419327 K) :
    pullback A.X.hom (w756521 (algebraMap K w340002)) ⟶ pullback A.X.hom (w756521 (algebraMap K w340002)) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ w756521 (g.1 : w340002 →+* w340002)) (by
    rw [Category.assoc, w630192, pullback.condition])

noncomputable def v762676 (P : w207321 A) :
    Spec (.of w340002) ⟶ pullback A.X.hom (w756521 (algebraMap K w340002)) :=
  pullback.lift P.v207258 (𝟙 _) ((v739701.w866809 P).trans (Category.id_comp _).symm)

theorem w694415 (g : v419327 K) (P : w207321 A) :
    v762676 (g • P) ≫ hat A g = w756521 (g.1 : w340002 →+* w340002) ≫ v762676 P := by
  apply pullback.hom_ext
  · simp only [hat, v762676, Category.assoc, pullback.lift_fst]
    rfl
  · simp only [hat, v762676, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
      Category.id_comp, Category.comp_id]

theorem w985654 {φ : w207321 A →+ w207321 B} (h : w921563 φ) (g : v419327 K) :
    w921563 ((DistribSMul.toAddMonoidHom (w207321 B) g).comp
      (φ.comp (DistribSMul.toAddMonoidHom (w207321 A) g⁻¹))) := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨hat A g ≫ f, ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf, hat, pullback.lift_snd_assoc, Category.assoc, w630192]
  · obtain rfl : s = v762676 (g • g⁻¹ • P) := pullback.hom_ext
      (by rw [h₁, smul_inv_smul, v762676, pullback.lift_fst]) (by rw [h₂, v762676, pullback.lift_snd])
    rw [← Category.assoc, w694415, Category.assoc,
      ← h _ (v762676 (g⁻¹ • P)) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)]
    rfl

theorem w196662 {Ω : Type} [Field Ω] (B : w589644 K) (m : Spec (.of Ω) ⟶ B.X.left) :
    ∃ (R : CommRingCat) (j : Spec R ⟶ B.X.left) (_ : IsOpenImmersion j) (a : R ⟶ .of Ω)
      (b : CommRingCat.of K ⟶ R), Spec.map a ≫ j = m ∧ Spec.map b = j ≫ B.X.hom ∧
        b.hom.FiniteType := by
  obtain ⟨x⟩ : Nonempty (Spec (.of Ω)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (m x))
  have hr : Set.range m ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j m hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ B.X.hom)
  refine ⟨R, j, inferInstance, a, b, by rw [ha, IsOpenImmersion.lift_fac], hb, ?_⟩
  rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
  infer_instance

theorem w878050 {R : Type} [CommRing R] [Algebra K R] (c : R ⊗[K] w340002) : ∃ S : Finset w340002,
    ∀ σ : R ⊗[K] w340002 →+* R ⊗[K] w340002, (∀ r : R, σ (r ⊗ₜ 1) = r ⊗ₜ 1) →
      (∀ z ∈ S, σ (1 ⊗ₜ z) = 1 ⊗ₜ z) → σ c = c := by
  classical
  induction c using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun σ _ _ => map_zero σ⟩
  | tmul r z =>
    refine ⟨{z}, fun σ h h' => ?_⟩
    have : r ⊗ₜ[K] z = (r ⊗ₜ 1) * (1 ⊗ₜ z) := by simp
    rw [this, map_mul, h, h' z (by simp)]
  | add c d hc hd =>
    obtain ⟨S, hS⟩ := hc
    obtain ⟨T, hT⟩ := hd
    exact ⟨S ∪ T, fun σ h h' => by
      rw [map_add, hS σ h fun z hz => h' z (by simp [hz]), hT σ h fun z hz => h' z (by simp [hz])]⟩

theorem w832286 (A : w589644 K) :
    IsIntegral (pullback A.X.hom (w756521 (algebraMap K w340002))) :=
  have : IsLocallyNoetherian (pullback A.X.hom (w756521 (algebraMap K w340002))) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd _ _)
  GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd _ _)

theorem w278811 (A : w589644 K) : ∃ (Ω : Type) (_ : Field Ω)
    (η : Spec (.of Ω) ⟶ pullback A.X.hom (w756521 (algebraMap K w340002))) (_ : IsDominant η)
    (σ : v419327 K → Ω →+* Ω), (∀ g, w756521 (σ g) ≫ η = η ≫ hat A g) ∧
      ∀ x : Ω, ∃ S : Finset w340002, ∀ g : v419327 K, (∀ z ∈ S, g.1 z = z) → σ g x = x := by
  classical
  obtain ⟨R, j, _, a, b, -, hb, -⟩ := w196662 A (0 : w207321 A).v207258
  let _ : Algebra K R := b.hom.toAlgebra
  have := w832286 A
  have : Nontrivial (R ⊗[K] w340002) := by
    have : Nontrivial R := a.hom.domain_nontrivial
    exact Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left K R w340002
      (algebraMap K w340002).injective
  let k : Spec (.of (R ⊗[K] w340002)) ⟶ pullback A.X.hom (w756521 (algebraMap K w340002)) :=
    (pullbackSpecIso K R w340002).inv ≫ pullback.map _ _ _ _ j (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans hb) (by simp)
  have w456038 : k ≫ pullback.fst _ _ = w756521 Algebra.TensorProduct.includeLeftRingHom ≫ j := by
    rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullbackSpecIso_inv_fst]
  have w475049 : k ≫ pullback.snd _ _ =
      w756521 (Algebra.TensorProduct.includeRight (R := K) (A := R) (B := w340002)).toRingHom := by
    rw [Category.assoc, pullback.lift_snd, Category.comp_id, pullbackSpecIso_inv_snd]
    rfl
  have : IsOpenImmersion k := inferInstance
  have : IsDomain (R ⊗[K] w340002) :=
    (affine_isIntegral_iff (.of (R ⊗[K] w340002))).1 (isIntegral_of_isOpenImmersion k)
  have : IsDominant k := ⟨k.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have inj := IsFractionRing.injective (R ⊗[K] w340002) (FractionRing (R ⊗[K] w340002))
  have : IsDominant (w756521 (algebraMap (R ⊗[K] w340002) (FractionRing (R ⊗[K] w340002)))) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2 
      (((RingHom.injective_iff_ker_eq_bot _).1 inj).trans_le bot_le)⟩
  let t : v419327 K → R ⊗[K] w340002 ≃+* R ⊗[K] w340002 := fun g => (Algebra.TensorProduct.congr
    (AlgEquiv.refl (R := K) (A₁ := R)) 
      ({ g.1 with commutes' := fun z => g.2 z z.2 } : w340002 ≃ₐ[K] w340002)).toRingEquiv
  have ht : ∀ g (r : R) (z : w340002), t g (r ⊗ₜ z) = r ⊗ₜ g.1 z := fun _ _ _ => rfl
  let σ : v419327 K → FractionRing (R ⊗[K] w340002) →+* FractionRing (R ⊗[K] w340002) := fun g =>
    (IsFractionRing.ringEquivOfRingEquiv (t g) : FractionRing (R ⊗[K] w340002) ≃+* _).toRingHom
  have hσ : ∀ g c, σ g (algebraMap (R ⊗[K] w340002) _ c) = algebraMap (R ⊗[K] w340002) _ (t g c) :=
    fun g c => IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
  refine ⟨FractionRing (R ⊗[K] w340002), inferInstance, w756521 (algebraMap _ _) ≫ k, inferInstance, σ,
    fun g => pullback.hom_ext ?_ ?_, fun x => ?_⟩
  · simp only [Category.assoc, hat, pullback.lift_fst, w456038]
    simp only [← Category.assoc, v739701.w463656]
    congr 2
    exact RingHom.ext fun r => (hσ g (r ⊗ₜ 1)).trans (by rw [ht, map_one]; rfl)
  · simp only [Category.assoc, hat, pullback.lift_snd, w475049, reassoc_of% w475049, v739701.w463656]
    congr 1
    exact RingHom.ext fun z => hσ g (1 ⊗ₜ z)
  · obtain ⟨c, d, -, rfl⟩ := IsFractionRing.div_surjective (A := R ⊗[K] w340002) x
    obtain ⟨S, hS⟩ := w878050 c
    obtain ⟨T, hT⟩ := w878050 d
    refine ⟨S ∪ T, fun g hg => ?_⟩
    have e1 : ∀ r : R, t g (r ⊗ₜ 1) = r ⊗ₜ 1 := fun r => by rw [ht, map_one]
    have e2 : ∀ z ∈ S ∪ T, t g (1 ⊗ₜ z) = 1 ⊗ₜ z := fun z hz => by rw [ht, hg z hz]
    rw [map_div₀, hσ, hσ]
    exact congrArg₂ (fun u v => algebraMap _ _ u / algebraMap _ _ v)
      (hS (t g).toRingHom e1 fun z hz => e2 z (by simp [hz]))
      (hT (t g).toRingHom e1 fun z hz => e2 z (by simp [hz]))

theorem w508911 {φ : w207321 A →+ w207321 B} (h : w921563 φ) : ∃ S : Finset w340002, ∀ g : v419327 K,
    (∀ z ∈ S, g.1 z = z) → ∀ P, φ (g • P) = g • φ P := by
  classical
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨Ω, _, η, _, σ, h1, h2⟩ := w278811 A
  obtain ⟨R, j, _, a, b, ha, hb, hft⟩ := w196662 B (η ≫ f)
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  choose S hS using h2
  refine ⟨T.biUnion fun r => S (a r), fun g hg P => w300491.ext ?_⟩
  have w628036 : (hat A g ≫ f) ≫ B.X.hom = f ≫ B.X.hom := by
    rw [Category.assoc, hf, hat, pullback.lift_snd_assoc, Category.assoc, w630192]
  have e0 : b ≫ a ≫ CommRingCat.ofHom (σ g) = b ≫ a := by
    apply Spec.map_injective
    simp only [Spec.map_comp, Category.assoc, hb, reassoc_of% ha]
    rw [reassoc_of% h1 g, ← Category.assoc (hat A g), w628036]
  have e1 : a ≫ CommRingCat.ofHom (σ g) = a := by
    ext z
    have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
    show σ g (a z) = a z
    induction hz using Algebra.adjoin_induction with
    | mem y hy => exact hS _ g fun w hw => hg w (Finset.mem_biUnion.2 ⟨y, hy, hw⟩)
    | algebraMap y => exact congrArg (fun f : CommRingCat.of K ⟶ .of Ω => f y) e0
    | add y y' _ _ h h' => rw [map_add, map_add, h, h']
    | mul y y' _ _ h h' => rw [map_mul, map_mul, h, h']
  have := w832286 A
  have e2 : hat A g ≫ f = f := ext_of_isDominant_of_isSeparated B.X.hom w628036 η (by
    rw [← reassoc_of% h1 g, ← ha, ← Category.assoc, ← Spec.map_comp, e1])
  show _ = w756521 (g.1 : w340002 →+* w340002) ≫ (φ P).v207258
  rw [h P (v762676 P) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _),
    h _ (v762676 (g • P)) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _), ← Category.assoc,
    ← w694415, Category.assoc, e2]

end v790910.w561542
