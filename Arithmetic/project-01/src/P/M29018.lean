import P.M06462
import P.M97962
import P.M97660
import P.M79121
import P.M74934
import P.M12958
import P.M18569
import P.M69450
import P.M18501

namespace v790910.w588463

open w217432 CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : w870640} {A : w589644 K} {B : w589644 F}

theorem w319556 {W Y S : Scheme.{0}} (t : W ⟶ Spec (.of w340002)) [LocallyOfFiniteType t]
    [IsReduced W] (i : Y ⟶ S) [IsSeparated i] {f g : W ⟶ Y} (h : f ≫ i = g ≫ i)
    (H : ∀ s : Spec (.of w340002) ⟶ W, s ≫ t = 𝟙 _ → s ≫ f = s ≫ g) : f = g := by
  have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace t
  refine ext_of_fromSpecResidueField_eq f g i (closedPoints W) ?_ (fun x hx => ?_) h
  · rw [dense_iff_closure_eq, closure_closedPoints]
  · rw [← cancel_epi (Spec.map (residueFieldIsoBase t x hx).hom), ← Category.assoc,
      ← Category.assoc]
    exact H (pointOfClosedPoint t x hx) (pointOfClosedPoint_comp t x hx)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

noncomputable def w610129 (m : Spec (.of Ω) ⟶ A.X.left) (h : m ≫ A.X.hom = w756521 a) : w300491 A a :=
  v127432 (Over.homMk m h)

theorem w962062 {f g : w199037 A ⟶ B.X.left} (h : f ≫ B.X.hom = g ≫ B.X.hom)
    (H : ∀ P : w207321 A, v762676 (RingHom.id w340002) (w433683 K) P ≫ f = v762676 (RingHom.id w340002) (w433683 K) P ≫ g) : f = g := by
  refine w319556 (pullback.snd _ _) B.X.hom h fun s hs => ?_
  have e : s = v762676 (RingHom.id w340002) (w433683 K) (w610129 (s ≫ pullback.fst _ _)
      (by rw [Category.assoc, pullback.condition, reassoc_of% hs])) :=
    pullback.hom_ext (by rw [w042697]; rfl) (by rw [w270225, w193968, hs])
  rw [e]
  exact H _

variable {φ φ' : w207321 A →+ w207321 B}

noncomputable def v207258 (h : w921563 φ) : w199037 A ⟶ B.X.left := h.choose

@[reassoc] theorem w832917 (h : w921563 φ) :
    v207258 h ≫ B.X.hom = pullback.snd _ _ ≫ w756521 (algebraMap F w340002) := h.choose_spec.1

theorem w886410 (h : w921563 φ) (P : w207321 A) : v762676 (RingHom.id w340002) (w433683 K) P ≫ v207258 h = (φ P).v207258 :=
  (h.choose_spec.2 P _ (w042697 _ _ _) (by rw [w270225, w193968])).symm

noncomputable def w316917 (h : w921563 φ) (e : w340002 →+* Ω) (ha : e.comp (algebraMap K w340002) = a)
    (hb : e.comp (algebraMap F w340002) = b) (P : w300491 A a) : w300491 B b :=
  w610129 (v762676 e ha P ≫ v207258 h) (by
    rw [Category.assoc, w832917, w270225_assoc, v739701.w463656, hb])

theorem w039396 (h : w921563 φ) (P : w207321 A) : w316917 h (RingHom.id w340002) (w433683 K) (w433683 F) P = φ P :=
  w300491.ext (w886410 h P)

section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of w340002))

noncomputable def val (h : w921563 φ) (x : Over.mk (t ≫ w756521 (algebraMap K w340002)) ⟶ A.X) :
    Over.mk (t ≫ w756521 (algebraMap F w340002)) ⟶ B.X :=
  Over.homMk (pullback.lift x.left t (Over.w x) ≫ v207258 h) ((Category.assoc _ _ _).trans (by
    rw [w832917, pullback.lift_snd_assoc]; rfl))

theorem w061271 (h : w921563 φ) {e : w340002 →+* Ω} (ha : e.comp (algebraMap K w340002) = a)
    (hb : e.comp (algebraMap F w340002) = b) (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = w756521 e)
    (x : Over.mk (t ≫ w756521 (algebraMap K w340002)) ⟶ A.X) :
    w700363 t hb s hs ≫ val t h x =
      (w316917 h e ha hb (v127432 (w700363 t ha s hs ≫ x))).hom := by
  apply Over.OverMorphism.ext
  change s ≫ pullback.lift _ _ _ ≫ v207258 h = v762676 _ _ _ ≫ v207258 h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, w042697]; rfl
  · rw [Category.assoc, pullback.lift_snd, w270225, hs]

theorem v939105 [LocallyOfFiniteType t] [IsReduced T] (h : w921563 φ)
    (x y : Over.mk (t ≫ w756521 (algebraMap K w340002)) ⟶ A.X) :
    val t h (x * y) = val t h x * val t h y := by
  apply Over.OverMorphism.ext
  refine w319556 t B.X.hom ((Over.w _).trans (Over.w _).symm) fun s hs => ?_
  have hs' : s ≫ t = w756521 (RingHom.id w340002) := by rw [hs, w193968]
  have k : w700363 t (w433683 F) s hs' ≫ val t h (x * y) =
      w700363 t (w433683 F) s hs' ≫ (val t h x * val t h y) := by
    rw [MonObj.comp_mul, w061271 t h (w433683 K), w061271 t h (w433683 K),
      w061271 t h (w433683 K), w039396, w039396, w039396, MonObj.comp_mul]
    exact congrArg w300491.hom (φ.map_add _ _)
  exact congrArg CommaMorphism.left k

end Add

theorem w495894 (h : w921563 φ) (e : w340002 →+* Ω) (ha : e.comp (algebraMap K w340002) = a)
    (hb : e.comp (algebraMap F w340002) = b) (P Q : w300491 A a) :
    w316917 h e ha hb (P + Q) = w316917 h e ha hb P + w316917 h e ha hb Q := by
  let u : w199037 A ⟶ Spec (.of w340002) := pullback.snd _ _
  let t : pullback u u ⟶ Spec (.of w340002) := pullback.fst u u ≫ u
  have : IsLocallyNoetherian (w199037 A) := LocallyOfFiniteType.isLocallyNoetherian u
  have : IsIntegral (pullback u u) := inferInstance
  let x : Over.mk (t ≫ w756521 (algebraMap K w340002)) ⟶ A.X :=
    Over.homMk (pullback.fst u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition]; exact (Category.assoc _ _ _).symm))
  let y : Over.mk (t ≫ w756521 (algebraMap K w340002)) ⟶ A.X :=
    Over.homMk (pullback.snd u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ _) pullback.condition.symm))
  let s : Spec (.of Ω) ⟶ pullback u u := pullback.lift (v762676 e ha P) (v762676 e ha Q)
    ((w270225 _ _ _).trans (w270225 _ _ _).symm)
  have hs : s ≫ t = w756521 e := (pullback.lift_fst_assoc _ _ _ _).trans (w270225 _ _ _)
  have hx : w700363 t ha s hs ≫ x = P.hom :=
    Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans (w042697 _ _ _))
  have hy : w700363 t ha s hs ≫ y = Q.hom :=
    Over.OverMorphism.ext ((pullback.lift_snd_assoc _ _ _ _).trans (w042697 _ _ _))
  have k := congrArg (w700363 t hb s hs ≫ ·) (v939105 t h x y)
  simp only [MonObj.comp_mul, w061271 t h ha] at k
  rw [hx, hy] at k
  exact k

noncomputable def ext (h : w921563 φ) (e : w340002 →+* Ω) (ha : e.comp (algebraMap K w340002) = a)
    (hb : e.comp (algebraMap F w340002) = b) : w300491 A a →+ w300491 B b :=
  AddMonoidHom.mk' (w316917 h e ha hb) (w495894 h e ha hb)

theorem w865817 (h : w921563 φ) {e : w340002 →+* Ω} (ha : e.comp (algebraMap K w340002) = a)
    (hb : e.comp (algebraMap F w340002) = b) {a' : K →+* Ω'} {b' : F →+* Ω'} (ψ : Ω →+* Ω')
    (ha' : ψ.comp a = a') (hb' : ψ.comp b = b') {e' : w340002 →+* Ω'} (he : ψ.comp e = e')
    (ha'' : e'.comp (algebraMap K w340002) = a') (w549568 : e'.comp (algebraMap F w340002) = b') (P : w300491 A a) :
    w300491.map B ψ hb' (ext h e ha hb P) = ext h e' ha'' w549568 (w300491.map A ψ ha' P) := by
  apply w300491.ext
  change w756521 ψ ≫ v762676 _ _ _ ≫ v207258 h = v762676 _ _ _ ≫ v207258 h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, w042697, w042697]; rfl
  · rw [Category.assoc, w270225, w270225, v739701.w463656, he]

theorem v249376 (h : w921563 φ) {e : w340002 →+* Ω} (ha : e.comp (algebraMap K w340002) = a)
    (hb : e.comp (algebraMap F w340002) = b) (P : w207321 A) :
    ext h e ha hb (w300491.map A e ha P) = w300491.map B e hb (φ P) := by
  rw [← w039396 h P]
  exact (w865817 h (w433683 K) (w433683 F) e ha hb rfl ha hb P).symm

noncomputable def w731930 (A : w589644 K) (g : v419327 K) : w199037 A ⟶ w199037 A :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ w756521 (g.1 : w340002 →+* w340002)) (by
    rw [Category.assoc, v739701.w463656, w815726, pullback.condition])

theorem w822234 (g : v419327 K) {e e' : w340002 →+* Ω} (he : e.comp (g.1 : w340002 →+* w340002) = e')
    (ha : e.comp (algebraMap K w340002) = a) (ha' : e'.comp (algebraMap K w340002) = a) (P : w300491 A a) :
    v762676 e ha P ≫ w731930 A g = v762676 e' ha' P := by
  refine pullback.hom_ext ?_ ?_
  · rw [w731930, Category.assoc, pullback.lift_fst, w042697, w042697]
  · rw [w731930, Category.assoc, pullback.lift_snd, w270225_assoc, w270225, v739701.w463656, he]

theorem w294526 (h : w921563 φ) {g : v419327 K} {g' : v419327 F} (hg : g.1 = g'.1) (P : w207321 A) :
    v762676 (RingHom.id w340002) (w433683 K) (g • P) ≫ w731930 A g ≫ v207258 h = (g' • φ P).v207258 := by
  rw [← Category.assoc, w822234 g (e' := g.1) rfl (w433683 K) (w815726 g)]
  exact congrArg w300491.v207258 ((v249376 h (w815726 g) (hg ▸ w815726 g') P).trans (by
    apply w300491.ext
    change w756521 _ ≫ _ = w756521 _ ≫ _
    rw [hg]))

theorem w914332 (h : w921563 φ) {g : v419327 K} {g' : v419327 F} (hg : g.1 = g'.1) :
    (w731930 A g ≫ v207258 h) ≫ B.X.hom = pullback.snd _ _ ≫ w756521 (algebraMap F w340002) := by
  rw [Category.assoc, w832917, w731930, pullback.lift_snd_assoc, Category.assoc, v739701.w463656, hg,
    w815726]

end v790910.w588463
