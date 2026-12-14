import P.M11475

noncomputable section

namespace w439130.w611278.w732448

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField w681870

namespace v732650

open IsLocalRing

lemma w846774 {X : Scheme.{0}} {A B : CommRingCat.{0}} [IsLocalRing A] [IsLocalRing B]
    (π : A ⟶ B) [IsLocalHom π.hom] (f : Spec A ⟶ X) :
    SpecToEquivOfLocalRing X B (Spec.map π ≫ f) =
      ⟨f (closedPoint A), Scheme.stalkClosedPointTo f ≫ π, by
        rw [CommRingCat.hom_comp]; infer_instance⟩ := by
  rw [← Equiv.eq_symm_apply, SpecToEquivOfLocalRing_symm_apply, Spec.map_comp,
    Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]

lemma w837194 {X : Scheme.{0}} {A B₁ B₂ : CommRingCat.{0}} [IsLocalRing A] [IsLocalRing B₁]
    [IsLocalRing B₂] (π₁ : A ⟶ B₁) (π₂ : A ⟶ B₂) [IsLocalHom π₁.hom] [IsLocalHom π₂.hom]
    (hπ : ∀ a b : A, π₁ a = π₁ b → π₂ a = π₂ b → a = b) {f g : Spec A ⟶ X}
    (h₁ : Spec.map π₁ ≫ f = Spec.map π₁ ≫ g) (h₂ : Spec.map π₂ ≫ f = Spec.map π₂ ≫ g) :
    f = g := by
  have e₁ := congrArg (SpecToEquivOfLocalRing X B₁) h₁
  have e₂ := congrArg (SpecToEquivOfLocalRing X B₂) h₂
  rw [w846774, w846774, SpecToEquivOfLocalRing_eq_iff] at e₁ e₂
  obtain ⟨hx, k₁⟩ := e₁
  obtain ⟨_, k₂⟩ := e₂
  apply (SpecToEquivOfLocalRing X A).injective
  rw [SpecToEquivOfLocalRing_eq_iff]
  refine ⟨hx, ?_⟩
  ext a
  apply hπ
  · have h := congrArg (fun φ => CommRingCat.Hom.hom φ a) k₁
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h ⊢
    exact h
  · have h := congrArg (fun φ => CommRingCat.Hom.hom φ a) k₂
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h ⊢
    exact h

variable (k K : Type) [CommRing k] [Field K] [Algebra k K]

instance w027499 : IsLocalRing (TrivSqZeroExt K (K × K)) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => by
    simp only [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_sub,
      TrivSqZeroExt.fst_one, isUnit_iff_ne_zero]
    by_cases h : x.fst = 0 <;> simp [h]

abbrev v182749 {M N : Type} [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M] [IsCentralScalar K M]
    [Module k M] [IsScalarTower k K M] [AddCommGroup N] [Module K N] [Module Kᵐᵒᵖ N]
    [IsCentralScalar K N] [Module k N] [IsScalarTower k K N] (f : M →ₗ[K] N) :
    TrivSqZeroExt K M →ₐ[k] TrivSqZeroExt K N :=
  (TrivSqZeroExt.map f).restrictScalars k

section maps

variable {M N P : Type} [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M] [IsCentralScalar K M]
  [Module k M] [IsScalarTower k K M] [AddCommGroup N] [Module K N] [Module Kᵐᵒᵖ N]
  [IsCentralScalar K N] [Module k N] [IsScalarTower k K N] [AddCommGroup P] [Module K P]
  [Module Kᵐᵒᵖ P] [IsCentralScalar K P] [Module k P] [IsScalarTower k K P]

lemma w168243 (f : M →ₗ[K] N) (g : N →ₗ[K] P) : (v182749 k K g).comp (v182749 k K f) = v182749 k K (g ∘ₗ f) :=
  AlgHom.ext fun x => TrivSqZeroExt.ext (by simp) (by simp)

lemma w092331 : v182749 k K (LinearMap.id : M →ₗ[K] M) = AlgHom.id k _ :=
  AlgHom.ext fun x => TrivSqZeroExt.ext (by simp) (by simp)

lemma w178505 : v182749 k K (0 : M →ₗ[K] N) =
    (TrivSqZeroExt.inlAlgHom k K N).comp (TrivSqZeroExt.fstHom k K M) :=
  AlgHom.ext fun x => TrivSqZeroExt.ext (by simp) (by simp)

instance w257538 (f : M →ₗ[K] N) :
    IsLocalHom ((v182749 k K f : TrivSqZeroExt K M →ₐ[k] TrivSqZeroExt K N) :
      TrivSqZeroExt K M →+* TrivSqZeroExt K N) :=
  ⟨fun x hx => by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst] at hx ⊢
    simpa using hx⟩

end maps

lemma w463656 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra k R]
    [Algebra k S] [Algebra k T] (ψ : R →ₐ[k] S) (χ : S →ₐ[k] T) :
    w756521 (χ.comp ψ) = w756521 χ ≫ w756521 ψ := by
  ext1
  simp [w756521, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

lemma w193968 {R : Type} [CommRing R] [Algebra k R] : w756521 (AlgHom.id k R) = 𝟙 _ := by
  ext1
  simp [w756521]

lemma w474869 {X : Over (Spec (.of k))} {f g : spec k (TrivSqZeroExt K (K × K)) ⟶ X}
    (h₁ : w756521 (v182749 k K (LinearMap.fst K K K)) ≫ f = w756521 (v182749 k K (LinearMap.fst K K K)) ≫ g)
    (h₂ : w756521 (v182749 k K (LinearMap.snd K K K)) ≫ f = w756521 (v182749 k K (LinearMap.snd K K K)) ≫ g) :
    f = g := by
  ext1
  let π₁ : CommRingCat.of (TrivSqZeroExt K (K × K)) ⟶ CommRingCat.of (DualNumber K) :=
    CommRingCat.ofHom ((v182749 k K (LinearMap.fst K K K) : _ →ₐ[k] DualNumber K) : _ →+* DualNumber K)
  let π₂ : CommRingCat.of (TrivSqZeroExt K (K × K)) ⟶ CommRingCat.of (DualNumber K) :=
    CommRingCat.ofHom ((v182749 k K (LinearMap.snd K K K) : _ →ₐ[k] DualNumber K) : _ →+* DualNumber K)
  have i₁ : IsLocalHom π₁.hom := w257538 k K _
  have i₂ : IsLocalHom π₂.hom := w257538 k K _
  refine w837194 π₁ π₂ ?_ ?_ ?_
  · intro a b ha hb
    have e₁ := congrArg TrivSqZeroExt.fst ha
    have e₂ := congrArg TrivSqZeroExt.snd ha
    have e₃ := congrArg TrivSqZeroExt.snd hb
    simp [π₁, π₂] at e₁ e₂ e₃
    exact TrivSqZeroExt.ext e₁ (Prod.ext e₂ e₃)
  · have h := congrArg CommaMorphism.left h₁
    simp only [w756521, Over.comp_left, Over.homMk_left] at h
    exact h
  · have h := congrArg CommaMorphism.left h₂
    simp only [w756521, Over.comp_left, Over.homMk_left] at h
    exact h

lemma pull {X : Over (Spec (.of k))} {M N P : Type} [AddCommGroup M] [Module K M]
    [Module Kᵐᵒᵖ M] [IsCentralScalar K M] [Module k M] [IsScalarTower k K M] [AddCommGroup N]
    [Module K N] [Module Kᵐᵒᵖ N] [IsCentralScalar K N] [Module k N] [IsScalarTower k K N]
    [AddCommGroup P] [Module K P] [Module Kᵐᵒᵖ P] [IsCentralScalar K P] [Module k P]
    [IsScalarTower k K P] (f : M →ₗ[K] N) (g : N →ₗ[K] P) (v : spec k (TrivSqZeroExt K M) ⟶ X) :
    w756521 (v182749 k K g) ≫ w756521 (v182749 k K f) ≫ v = w756521 (v182749 k K (g ∘ₗ f)) ≫ v := by
  rw [← Category.assoc, ← w463656, w168243]

section point

variable {k K} (G : w873680 k) (v : spec k (DualNumber K) ⟶ G.X)

lemma v122109 : w756521 (v182749 k K (LinearMap.id : K →ₗ[K] K)) ≫ v = v := by
  rw [w092331, w193968, Category.id_comp]

variable (w573381 : w756521 (TrivSqZeroExt.fstHom k K K) ≫ v = 1)
include w573381

lemma w018069 : w756521 (v182749 k K (0 : K →ₗ[K] K)) ≫ v = 1 := by
  rw [w178505, w463656, Category.assoc, w573381, MonObj.comp_one]

lemma add (c d : K) : w756521 (v182749 k K ((c + d) • LinearMap.id : K →ₗ[K] K)) ≫ v =
    (w756521 (v182749 k K (c • LinearMap.id : K →ₗ[K] K)) ≫ v) *
      (w756521 (v182749 k K (d • LinearMap.id : K →ₗ[K] K)) ≫ v) := by
  have key : w756521 (v182749 k K (LinearMap.prod LinearMap.id LinearMap.id)) ≫ v =
      (w756521 (v182749 k K (LinearMap.inl K K K)) ≫ v) *
        (w756521 (v182749 k K (LinearMap.inr K K K)) ≫ v) := by
    apply w474869
    · rw [MonObj.comp_mul, pull, pull, pull]
      have e₁ : LinearMap.fst K K K ∘ₗ LinearMap.prod LinearMap.id LinearMap.id = LinearMap.id := by
        ext; simp
      have e₂ : LinearMap.fst K K K ∘ₗ LinearMap.inl K K K = LinearMap.id := by ext; simp
      have e₃ : LinearMap.fst K K K ∘ₗ LinearMap.inr K K K = 0 := by ext; simp
      rw [e₁, e₂, e₃, v122109, w018069 G v w573381, _root_.mul_one]
    · rw [MonObj.comp_mul, pull, pull, pull]
      have e₁ : LinearMap.snd K K K ∘ₗ LinearMap.prod LinearMap.id LinearMap.id = LinearMap.id := by
        ext; simp
      have e₂ : LinearMap.snd K K K ∘ₗ LinearMap.inl K K K = 0 := by ext; simp
      have e₃ : LinearMap.snd K K K ∘ₗ LinearMap.inr K K K = LinearMap.id := by ext; simp
      rw [e₁, e₂, e₃, v122109, w018069 G v w573381, _root_.one_mul]
  have h := congrArg
    (w756521 (v182749 k K (LinearMap.coprod (c • LinearMap.id) (d • LinearMap.id) : K × K →ₗ[K] K)) ≫ ·)
    key
  simp only [MonObj.comp_mul, pull] at h
  have f₁ : LinearMap.coprod (c • LinearMap.id) (d • LinearMap.id) ∘ₗ
      LinearMap.prod LinearMap.id LinearMap.id = (c + d) • (LinearMap.id : K →ₗ[K] K) := by
    ext; simp [add_smul]
  have f₂ : LinearMap.coprod (c • LinearMap.id) (d • LinearMap.id) ∘ₗ LinearMap.inl K K K =
      c • (LinearMap.id : K →ₗ[K] K) := by ext; simp
  have f₃ : LinearMap.coprod (c • LinearMap.id) (d • LinearMap.id) ∘ₗ LinearMap.inr K K K =
      d • (LinearMap.id : K →ₗ[K] K) := by ext; simp
  rwa [f₁, f₂, f₃] at h

lemma pow (n : ℕ) : w756521 (v182749 k K ((n : K) • LinearMap.id : K →ₗ[K] K)) ≫ v = v ^ n := by
  induction n with
  | zero => simpa using w018069 G v w573381
  | succ n ih => rw [Nat.cast_succ, add G v w573381, ih, one_smul, v122109, pow_succ]

end point

end v732650

theorem w020915 : v732650 := by
  intro k K _ _ _ G n v hn w573381 w865778
  have h := v732650.pow G v w573381 n
  rw [w865778] at h
  have e : ((n : K)⁻¹ • LinearMap.id) ∘ₗ ((n : K) • LinearMap.id) = (LinearMap.id : K →ₗ[K] K) := by
    ext; simp [hn]
  rw [← v732650.v122109 G v, ← e, ← v732650.pull, h, MonObj.comp_one]

end w439130.w611278.w732448
