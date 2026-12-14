import P.M06462
import P.M97962
import P.M97660
import P.M79121
import P.M74934
import P.M12958
import P.M18569
import P.M29018
import P.M13168
import P.M72377
import P.M26732
import P.M19504
import P.M16361
import P.M50096

open w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace w357067.w664428

variable {K F M M' : w870640} {A : w589644 K} {B : w589644 F} {e : w340002 →+* ℂ} {ε : ℚ → w340002} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ w632472 A e}
  {j' : V (Fin g') →+ w632472 B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : w811617 (Fin g) →+ v790910.w207321 A} {π' : w811617 (Fin g') →+ v790910.w207321 B}
section
open Limits w588463 MonObj

theorem w882544 {Z : Scheme.{0}} (y : Spec (.of ℂ) ⟶ Z) {R : CommRingCat.{0}} (θ : Spec R ⟶ Z)
    [IsOpenImmersion θ] (h : y (IsLocalRing.closedPoint ℂ) ∈ Set.range θ) :
    ∃ w : R →+* ℂ, y = w756521 w ≫ θ := by
  obtain ⟨w, hw⟩ := Spec.map_surjective (IsOpenImmersion.lift θ y (by
    rintro _ ⟨x, rfl⟩
    rwa [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]))
  exact ⟨w.hom, by rw [w756521, CommRingCat.ofHom_hom, hw]; exact (IsOpenImmersion.lift_fac _ _ _).symm⟩

theorem w639004 {R S : Type} [CommRing R] [CommRing S] {a b : R →+* S} (h : w756521 a = w756521 b) :
    a = b := congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem w289778 {L : Type} [Field L] (i : L →+* ℂ) : Epi (w756521 i) := by
  have : Flat (w756521 i) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := i.toAlgebra
    exact (inferInstance : Module.Flat L ℂ)
  have : Surjective (w756521 i) := ⟨fun x => ⟨IsLocalRing.closedPoint ℂ, Subsingleton.elim _ _⟩⟩
  exact Flat.epi_of_flat_of_surjective _

theorem w628616 {Z : Scheme.{0}} {L : Type} [Field L] (i : L →+* ℂ) (y : Spec (.of ℂ) ⟶ Z)
    (h : ∀ σ : RingAut ℂ, (∀ z, σ (i z) = i z) → w756521 (σ : ℂ →+* ℂ) ≫ y = y) :
    ∃ y₀ : Spec (.of L) ⟶ Z, w756521 i ≫ y₀ = y := by
  obtain ⟨R, θ, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := y (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨w, rfl⟩ := w882544 y θ hy
  have m : ∀ r, w r ∈ i.fieldRange := fun r => by
    simpa using w985020 1 i.fieldRange (x := w r) fun σ hσ => by
      have := h σ fun z => hσ _ ⟨z, rfl⟩
      rw [← Category.assoc, cancel_mono, v739701.w463656] at this
      exact RingHom.congr_fun (w639004 this) r
  refine ⟨w756521 ((i.rangeRestrictFieldEquiv.symm : _ →+* L).comp (w.codRestrict _ m)) ≫ θ, ?_⟩
  rw [← Category.assoc, v739701.w463656]
  exact congrArg (w756521 · ≫ θ) (RingHom.ext fun r =>
    congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply ⟨_, m r⟩))

theorem w928633 {W : Scheme.{0}} [IsIntegral W] (t : W ⟶ Spec (.of w340002)) [LocallyOfFiniteType t]
    (e : w340002 →+* ℂ) : ∃ i : W.functionField →+* ℂ,
      (w756521 i ≫ W.fromSpecStalk _) ≫ t = w756521 e ∧ IsDominant (w756521 i ≫ W.fromSpecStalk _) ∧
      ∀ ξ : Spec (.of ℂ) ⟶ W, IsDominant ξ →
        ∃ σ : RingAut ℂ, w756521 (σ : ℂ →+* ℂ) ≫ w756521 i ≫ W.fromSpecStalk _ = ξ := by
  have := w610023
  have : Countable W.functionField := by
    obtain ⟨_, ⟨U, hU, rfl⟩, x, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (genericPoint W)) isOpen_univ
    have : Nonempty U := ⟨⟨_, x⟩⟩
    have := functionField_isFractionRing_of_isAffineOpen W U hU
    have k := t.finiteType_appLE (U := ⊤) (isAffineOpen_top _) hU le_top
    have : Countable Γ(Spec (.of w340002), ⊤) :=
      (Scheme.ΓSpecIso (.of w340002)).commRingCatIsoToRingEquiv.injective.countable
    let _ := (t.appLE ⊤ U le_top).hom.toAlgebra
    obtain ⟨n, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 k
    have : Countable (MvPolynomial (Fin n) Γ(Spec (.of w340002), ⊤)) := Cardinal.mk_le_aleph0_iff.1
      (MvPolynomial.cardinalMk_le_max.trans (by simp [Cardinal.natCast_lt_aleph0.le]))
    have := hp.countable
    exact Function.Surjective.countable (f := fun q : Γ(W, U) × Γ(W, U) =>
      algebraMap _ W.functionField q.1 / algebraMap _ _ q.2) fun z =>
        let ⟨a, b, _, c⟩ := IsFractionRing.div_surjective (A := Γ(W, U)) z; ⟨(a, b), c⟩
  obtain ⟨a, ha⟩ := Spec.map_surjective (W.fromSpecStalk (genericPoint W) ≫ t)
  obtain ⟨L, _, _, e', f, r, h1, h2, h3⟩ := w505266 e
    ((algebraMap W.functionField (AlgebraicClosure W.functionField)).comp a.hom)
    (Set.countable_range (algebraMap W.functionField (AlgebraicClosure W.functionField)))
  let i₀ : W.functionField →+* L := (f.rangeRestrictFieldEquiv.symm : f.fieldRange →+* L).comp
    ((algebraMap _ _).codRestrict _ fun z => h3 ⟨z, rfl⟩)
  have w674330 : ∀ z, f (i₀ z) = algebraMap _ _ z := fun z =>
    congrArg Subtype.val (f.rangeRestrictFieldEquiv.apply_symm_apply _)
  clear_value i₀
  refine ⟨r.comp i₀, ?_, ⟨?_⟩, fun ξ hξ => ?_⟩
  · have : (r.comp i₀).comp a.hom = e := h2 ▸ RingHom.ext fun z =>
      congrArg r (f.injective ((w674330 _).trans (RingHom.congr_fun h1 z).symm))
    rw [Category.assoc, ← ha, ← this]
    exact v739701.w463656 (r.comp i₀) a.hom
  · refine Dense.mono (s₁ := {genericPoint W}) ?_ (dense_iff_closure_eq.2 (genericPoint_closure W))
    rintro _ rfl
    refine ⟨IsLocalRing.closedPoint ℂ, ?_⟩
    exact (Scheme.Hom.comp_apply _ _ _).trans ((congrArg _ (Subsingleton.elim
      (α := PrimeSpectrum W.functionField) _ _)).trans Scheme.fromSpecStalk_closedPoint)
  · have q : ξ (IsLocalRing.closedPoint ℂ) = genericPoint W := IsGenericPoint.eq
      ((hξ.denseRange.mono (by
        rintro _ ⟨x, rfl⟩
        rw [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]
        rfl)).closure_eq) (genericPoint_spec W)
    obtain ⟨b, hb⟩ : ∃ b : W.presheaf.stalk (genericPoint W) ⟶ .of ℂ,
        Spec.map b ≫ W.fromSpecStalk _ = ξ :=
      q ▸ ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk ξ⟩
    obtain ⟨σ, hσ⟩ := w240783 (L := W.functionField) (r.comp i₀) b.hom
    refine ⟨σ, ?_⟩
    rw [← Category.assoc, v739701.w463656, ← hb]
    exact congrArg (w756521 · ≫ _) (RingHom.ext (g := b.hom) hσ)

theorem w874672 {W Z S T : Scheme.{0}} [AlgebraicGeometry.IsReduced W] (C : W.OpenCover)
    (ρ : ∀ i, C.X i ⟶ Z) {p : Z ⟶ S} [AlgebraicGeometry.IsSeparated p] {q : W ⟶ S}
    (w : ∀ i, ρ i ≫ p = C.f i ≫ q) {ξ : T ⟶ W} [IsDominant ξ] {y : T ⟶ Z} (ζ : ∀ i, T ⟶ C.X i)
    (w617143 : ∀ i, ζ i ≫ C.f i = ξ) (w020316 : ∀ i, ζ i ≫ ρ i = y) :
    ∃ G : W ⟶ Z, G ≫ p = q ∧ ∀ i, C.f i ≫ G = ρ i := by
  have w733344 := C.ι_glueMorphisms ρ fun P P' => by
    have := isReduced_of_isOpenImmersion (pullback.fst (C.f P) (C.f P') ≫ C.f P)
    have e := (w617143 P).trans (w617143 P').symm
    have : IsDominant (pullback.lift _ _ e ≫ pullback.fst (C.f P) (C.f P') ≫ C.f P) := by
      rwa [pullback.lift_fst_assoc, w617143]
    have := IsDominant.of_comp_of_isOpenImmersion (pullback.lift _ _ e)
      (pullback.fst (C.f P) (C.f P') ≫ C.f P)
    refine ext_of_isDominant_of_isSeparated p ?_ (pullback.lift _ _ e) ?_
    · rw [Category.assoc, Category.assoc, w, w, pullback.condition_assoc]
    · rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, w020316, w020316]
  exact ⟨_, C.hom_ext _ _ fun P => by rw [reassoc_of% w733344 P, w], w733344⟩

def w220534 {T : Scheme.{0}} (t : T ⟶ Spec (.of w340002)) (P : v790910.w207321 A) :
    Over.mk (t ≫ w756521 (algebraMap K w340002)) ⟶ A.X :=
  (Over.homMk t rfl : _ ⟶ spec (algebraMap K w340002)) ≫ P.hom

theorem w058888 {T : Scheme.{0}} {t : T ⟶ Spec (.of w340002)} {R : Type} [CommRing R] {c : w340002 →+* R}
    {s : Spec (.of R) ⟶ T} (hs : s ≫ t = w756521 c) {a} (ha : c.comp (algebraMap K w340002) = a)
    (x : Over.mk (t ≫ w756521 (algebraMap K w340002)) ⟶ A.X) {Q : w300491 A a} (h : s ≫ x.left = Q.v207258)
    (P : v790910.w207321 A) : s ≫ (x * w220534 t P).left = (Q + w300491.map A c ha P).v207258 := by
  have := MonObj.comp_mul (w700363 t ha s hs) x (w220534 t P)
  rw [show w700363 t ha s hs ≫ x = Q.hom from Over.OverMorphism.ext h,
    show w700363 t ha s hs ≫ w220534 t P = (w300491.map A c ha P).hom from Over.OverMorphism.ext
      ((Category.assoc s t P.v207258).symm.trans (congrArg (· ≫ P.v207258) hs))] at this
  exact congrArg CommaMorphism.left this

theorem w133828 (P : v790910.w207321 A) : w300491.map A (RingHom.id w340002) (w433683 K) P = P :=
  w300491.ext ((congrArg (· ≫ P.v207258) (w193968 w340002)).trans (Category.id_comp _))

def w009343 (P : v790910.w207321 A) : w199037 A ⟶ w199037 A :=
  pullback.lift ((Over.homMk (pullback.fst _ _) pullback.condition * w220534 (pullback.snd _ _) P :
    Over.mk (_ ≫ _) ⟶ A.X).left) (pullback.snd _ _) (Over.w _)

@[reassoc] theorem w369514 (P : v790910.w207321 A) : w009343 P ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

@[reassoc] theorem w241868 {R : Type} [CommRing R] {c : w340002 →+* R} {a}
    (ha : c.comp (algebraMap K w340002) = a) (Q : w300491 A a) (P : v790910.w207321 A) :
    v762676 c ha Q ≫ w009343 P = v762676 c ha (Q + w300491.map A c ha P) := pullback.hom_ext
  (by rw [Category.assoc, w009343, pullback.lift_fst, w042697]
      exact w058888 (w270225 _ _ _) ha _ (w042697 _ _ _) P)
  (by rw [Category.assoc, w369514, w270225, w270225])

theorem w281378 {P Q : v790910.w207321 A} (h : P + Q = 0) : w009343 P ≫ w009343 Q = 𝟙 _ := pullback.hom_ext
  (w962062 (by simp only [Category.assoc, pullback.condition, w369514_assoc, Category.id_comp])
    fun R => by
      rw [Category.assoc, w241868_assoc, w241868_assoc, add_assoc, ← map_add, h, map_zero, add_zero,
        Category.id_comp])
  (by rw [Category.assoc, w369514, w369514, Category.id_comp])

instance (P : v790910.w207321 A) : IsIso (w009343 P) :=
  ⟨w009343 (-P), w281378 (add_neg_cancel P), w281378 (neg_add_cancel P)⟩

theorem w019109 {R : Type} [CommRing R] {c : w340002 →+* R} {a} (ha : c.comp (algebraMap K w340002) = a)
    {s : Spec (.of R) ⟶ w199037 A} (hs : s ≫ pullback.snd _ _ = w756521 c) : ∃ Q, s = v762676 c ha Q :=
  ⟨w610129 (s ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, reassoc_of% hs, v739701.w463656, ha]),
    pullback.hom_ext (by rw [w042697]; rfl) (by rw [w270225, hs])⟩

theorem w320139 (f : w632472 A e →+ w632472 B e) (h : ∀ (σ : RingAut ℂ) (k : ∀ z, σ (e z) = e z) Q,
    f (w391106 A (fun z _ => k z) Q) = w391106 B (fun z _ => k z) (f Q)) :
    ∃ φ : v790910.w207321 A →+ v790910.w207321 B, w921563 φ ∧ ∀ P, w300491.map B e rfl (φ P) = f (w300491.map A e rfl P) := by
  have := w289778 e
  choose φ hφ using fun P : v790910.w207321 A => show ∃ R, w300491.map B e rfl R = f (w300491.map A e rfl P) by
    obtain ⟨y, hy⟩ := w628616 e (f (w300491.map A e rfl P)).v207258 fun σ k => congrArg w300491.v207258
      ((h σ k _).symm.trans (congrArg f (w409063.w462507 (RingHom.ext k) _ _ rfl P)))
    exact ⟨w610129 y (by rw [← cancel_epi (w756521 e), reassoc_of% hy, v739701.w866809, v739701.w463656]),
      w300491.ext hy⟩
  let φ' := AddMonoidHom.mk' φ fun P Q => w350878 B e rfl (by simp only [hφ, map_add])
  refine ⟨φ', ?_, hφ⟩
  obtain ⟨i, w674330, w399631, w514551⟩ := w928633 (pullback.snd _ _ : w199037 A ⟶ _) e
  obtain ⟨Q, hQ⟩ := w019109 rfl w674330
  have mv : ∀ (σ : RingAut ℂ) R, w756521 (σ : ℂ →+* ℂ) ≫ v762676 e rfl Q = v762676 e rfl R →
      w756521 (σ : ℂ →+* ℂ) ≫ (f Q).v207258 = (f R).v207258 := fun σ R c => by
    have k := congrArg (· ≫ pullback.snd _ _) c
    have k' := congrArg (· ≫ pullback.fst _ _) c
    simp only [Category.assoc, w270225, w042697, v739701.w463656] at k k'
    exact congrArg w300491.v207258 ((h σ (RingHom.congr_fun (w639004 k)) Q).symm.trans (congrArg f (w300491.ext k')))
  obtain ⟨y, hy⟩ := w628616 i (f Q).v207258 fun σ k => mv σ Q (by
    rw [← hQ, ← Category.assoc, v739701.w463656, RingHom.ext (f := RingHom.comp _ i) k])
  have := w289778 i
  obtain ⟨U, hU, ρ, r1, r2⟩ := spread_out_of_isGermInjective'
    ((pullback.snd _ _ : w199037 A ⟶ _) ≫ w756521 (algebraMap F w340002)) B.X.hom (x := genericPoint _) y
    ((cancel_epi (w756521 i)).1 ((Category.assoc _ _ _).symm.trans (by
      rw [hy, v739701.w866809, ← v739701.w463656, ← w674330, Category.assoc, Category.assoc])))
  obtain ⟨ξ, n1, w570428⟩ : ∃ ξ : Spec (.of ℂ) ⟶ U, ξ ≫ U.ι = v762676 e rfl Q ∧ ξ ≫ ρ = (f Q).v207258 :=
    ⟨w756521 i ≫ U.fromSpecStalkOfMem _ hU, by
      rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]; exact hQ, by
      rw [Category.assoc, ← r1]; exact hy⟩
  rw [hQ] at w399631 w514551
  let t := U.ι ≫ (pullback.snd _ _ : w199037 A ⟶ _)
  let r : Over.mk (t ≫ w756521 (algebraMap F w340002)) ⟶ B.X :=
    Over.homMk ρ (r2.trans (Category.assoc _ _ _).symm)
  have : JacobsonSpace U := LocallyOfFiniteType.jacobsonSpace t
  have : JacobsonSpace (w199037 A) := LocallyOfFiniteType.jacobsonSpace (pullback.snd _ _ : w199037 A ⟶ _)
  obtain ⟨x₀, -, c₀⟩ := nonempty_inter_closedPoints (X := U) (Z := Set.univ) ⟨⟨_, hU⟩, trivial⟩
    isClosed_univ.isLocallyClosed
  obtain ⟨s, hs⟩ : ∃ s, s ≫ t = w756521 (RingHom.id w340002) :=
    ⟨_, (pointOfClosedPoint_comp t x₀ c₀).trans (w193968 w340002).symm⟩
  obtain ⟨P₀, h₀⟩ := w019109 (w433683 K) ((Category.assoc _ _ _).trans hs)
  have st : ∀ P, s ≫ U.ι ≫ w009343 (P - P₀) = v762676 _ (w433683 K) P := fun P => by
    rw [reassoc_of% h₀, w241868, w133828, add_sub_cancel]
  let R₀ : v790910.w207321 B := v127432 (w700363 t (w433683 F) s hs ≫ r)
  let C : (w199037 A).OpenCover := Scheme.Cover.mkOfCovers (v790910.w207321 A) (fun _ => U)
    (fun P => U.ι ≫ w009343 (P - P₀)) (fun x => by
      by_contra c
      obtain ⟨z, w617143, w020316⟩ := nonempty_inter_closedPoints
        (Z := (⋃ P, Set.range (U.ι ≫ w009343 (P - P₀)))ᶜ) ⟨x, by simpa using c⟩
        (isOpen_iUnion fun P => IsOpenImmersion.isOpen_range _).isClosed_compl.isLocallyClosed
      obtain ⟨P, hP⟩ := w019109 (w433683 K)
        ((pointOfClosedPoint_comp (pullback.snd _ _ : w199037 A ⟶ _) z w020316).trans (w193968 w340002).symm)
      refine w617143 (Set.mem_iUnion.2 ⟨P, s (IsLocalRing.closedPoint w340002), ?_⟩)
      refine (Scheme.Hom.comp_apply _ _ _).symm.trans ?_
      rw [st, ← hP]
      exact pointOfClosedPoint_apply ..) fun _ => inferInstance
  choose ζ w617143 w020316 using fun P : v790910.w207321 A => show ∃ ζ : Spec (.of ℂ) ⟶ U,
      ζ ≫ U.ι ≫ w009343 (P - P₀) = v762676 e rfl Q ∧ ζ ≫ (r * w220534 t (φ P - R₀)).left =
        (f Q + f (w300491.map A e rfl P₀) - w300491.map B e rfl R₀).v207258 by
    obtain ⟨σ, hσ⟩ := w514551 (v762676 e rfl Q ≫ w009343 (P₀ - P)) inferInstance
    refine ⟨w756521 (σ : ℂ →+* ℂ) ≫ ξ, by
      rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, w281378 (by abel), Category.comp_id], ?_⟩
    rw [w241868] at hσ
    refine (w058888 (c := e) (by rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, w270225]) rfl r
      ((Category.assoc _ _ _).trans ((congrArg _ w570428).trans (mv σ _ hσ))) _).trans (congrArg _ ?_)
    simp only [map_add, map_sub, hφ]
    abel
  obtain ⟨G, g1, g2⟩ := w874672 C (fun P => (r * w220534 t (φ P - R₀)).left) (p := B.X.hom)
    (q := pullback.snd _ _ ≫ w756521 (algebraMap F w340002)) (fun P => (Over.w _).trans (by
      change (U.ι ≫ _) ≫ _ = (U.ι ≫ w009343 _) ≫ _
      rw [Category.assoc, Category.assoc, w369514_assoc])) ζ w617143 w020316
  refine ⟨G, g1, fun P q w087246 w105579 => ?_⟩
  obtain rfl : q = s ≫ U.ι ≫ w009343 (P - P₀) := (pullback.hom_ext (by rw [w087246, w042697])
    (by rw [w105579, w270225, w193968])).trans (st P).symm
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (s ≫ ·) (g2 P))).symm
  refine Eq.trans ?_ (w058888 hs (w433683 F) r (Q := R₀) rfl _).symm
  rw [w133828, add_sub_cancel]
  rfl

end

end w357067.w664428

end
