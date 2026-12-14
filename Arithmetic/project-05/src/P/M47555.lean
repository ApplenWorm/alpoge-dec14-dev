import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.ExtremalEpi
import P.M79665

section
open w403962.v227629
namespace w403962.w864268

open CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : w982096} {A : w667230 K} {B : w667230 F}

noncomputable abbrev w510644 (A : w667230 K) : Scheme.{0} :=
  pullback A.X.hom (w894328 (algebraMap K w456366))

instance : IsIntegral (w510644 A) :=
  GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

def w152342 (x : w475538 a ⟶ A.X) : w765524 A a := Additive.ofMul x

theorem w047455 (K : w982096) :
    (RingHom.id w456366).comp (algebraMap K w456366) = algebraMap K w456366 := rfl

noncomputable def w795208 (e : w456366 →+* Ω) (ha : e.comp (algebraMap K w456366) = a)
    (P : w765524 A a) :
    Spec (.of Ω) ⟶ w510644 A :=
  pullback.lift P.v036027 (w894328 e) (by
    rw [w009796, w261056, ha])

@[reassoc] theorem w057494 (e : w456366 →+* Ω) (ha : e.comp (algebraMap K w456366) = a)
    (P : w765524 A a) :
    w795208 e ha P ≫ pullback.fst _ _ = P.v036027 := pullback.lift_fst _ _ _

@[reassoc] theorem w292820 (e : w456366 →+* Ω) (ha : e.comp (algebraMap K w456366) = a)
    (P : w765524 A a) :
    w795208 e ha P ≫ pullback.snd _ _ = w894328 e := pullback.lift_snd _ _ _

theorem w825405 (R : Type) [CommRing R] : w894328 (RingHom.id R) = 𝟙 _ := by
  simp [w894328]

variable {φ φ' : w316265 A →+ w316265 B}
section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of w456366))

noncomputable def w302055 {e : w456366 →+* Ω} (ha : e.comp (algebraMap K w456366) = a)
    (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = w894328 e) :
    w475538 a ⟶ Over.mk (t ≫ w894328 (algebraMap K w456366)) :=
  Over.homMk s (by
    change s ≫ t ≫ _ = w894328 a
    rw [reassoc_of% hs, w261056, ha])

end Add

end w403962.w864268

end

section
open w403962.v227629
namespace w403962.w864268

open CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : w982096} {A : w667230 K} {B : w667230 F}

theorem w404378 {W Y S : Scheme.{0}} (t : W ⟶ Spec (.of w456366))
    [LocallyOfFiniteType t]
    [IsReduced W] (i : Y ⟶ S) [IsSeparated i] {f g : W ⟶ Y} (h : f ≫ i = g ≫ i)
    (H : ∀ s : Spec (.of w456366) ⟶ W, s ≫ t = 𝟙 _ → s ≫ f = s ≫ g) : f = g := by
  have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace t
  refine ext_of_fromSpecResidueField_eq f g i (closedPoints W) ?_ (fun x hx => ?_) h
  · rw [dense_iff_closure_eq, closure_closedPoints]
  · rw [← cancel_epi (Spec.map (residueFieldIsoBase t x hx).hom), ← Category.assoc,
      ← Category.assoc]
    exact H (pointOfClosedPoint t x hx) (pointOfClosedPoint_comp t x hx)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

noncomputable def w696867 (m : Spec (.of Ω) ⟶ A.X.left)
    (h : m ≫ A.X.hom = w894328 a) : w765524 A a :=
  w152342 (Over.homMk m h)

theorem w307366 {f g : w510644 A ⟶ B.X.left} (h : f ≫ B.X.hom = g ≫ B.X.hom)
    (H : ∀ P : w316265 A,
      w795208 (RingHom.id w456366) (w047455 K) P ≫ f = w795208
      (RingHom.id w456366) (w047455 K) P ≫ g) : f = g := by
  refine w404378 (pullback.snd _ _) B.X.hom h fun s hs => ?_
  have e : s = w795208 (RingHom.id w456366) (w047455 K)
    (w696867 (s ≫ pullback.fst _ _)
      (by rw [Category.assoc, pullback.condition, reassoc_of% hs])) :=
    pullback.hom_ext (by rw [w057494]; rfl) (by rw [w292820, w825405, hs])
  rw [e]
  exact H _

variable {φ φ' : w316265 A →+ w316265 B}

noncomputable def w552870 (h : w480440 φ) : w510644 A ⟶ B.X.left := h.choose

@[reassoc] theorem w782563 (h : w480440 φ) :
    w552870 h ≫ B.X.hom = pullback.snd _ _ ≫ w894328 (algebraMap F w456366) :=
      h.choose_spec.1

theorem w487887 (h : w480440 φ) (P : w316265 A) :
    w795208 (RingHom.id w456366) (w047455 K) P ≫ w552870 h =
    (φ P).v036027 :=
  (h.choose_spec.2 P _ (w057494 _ _ _) (by rw [w292820, w825405])).symm

noncomputable def w191401 (h : w480440 φ) (e : w456366 →+* Ω)
    (ha : e.comp (algebraMap K w456366) = a)
    (hb : e.comp (algebraMap F w456366) = b) (P : w765524 A a) : w765524 B b :=
  w696867 (w795208 e ha P ≫ w552870 h) (by
    rw [Category.assoc, w782563, w292820_assoc, w261056,
      hb])

theorem w100129 (h : w480440 φ) (P : w316265 A) :
    w191401 h (RingHom.id w456366) (w047455 K)
    (w047455 F) P = φ P :=
  w765524.ext (w487887 h P)

section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of w456366))

noncomputable def w639991 (h : w480440 φ)
    (x : Over.mk (t ≫ w894328 (algebraMap K w456366)) ⟶ A.X) :
    Over.mk (t ≫ w894328 (algebraMap F w456366)) ⟶ B.X :=
  Over.homMk (pullback.lift x.left t (Over.w x) ≫ w552870 h) ((Category.assoc _ _ _).trans (by
    rw [w782563, pullback.lift_snd_assoc]; rfl))

theorem w568146 (h : w480440 φ) {e : w456366 →+* Ω}
    (ha : e.comp (algebraMap K w456366) = a)
    (hb : e.comp (algebraMap F w456366) = b) (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = w894328 e)
    (x : Over.mk (t ≫ w894328 (algebraMap K w456366)) ⟶ A.X) :
    w302055 t hb s hs ≫ w639991 t h x =
      (w191401 h e ha hb (w152342 (w302055 t ha s hs ≫ x))).w361092 := by
  apply Over.OverMorphism.ext
  change s ≫ pullback.lift _ _ _ ≫ w552870 h = w795208 _ _ _ ≫ w552870 h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, w057494]; rfl
  · rw [Category.assoc, pullback.lift_snd, w292820, hs]

theorem w299613 [LocallyOfFiniteType t] [IsReduced T] (h : w480440 φ)
    (x y : Over.mk (t ≫ w894328 (algebraMap K w456366)) ⟶ A.X) :
    w639991 t h (x * y) = w639991 t h x * w639991 t h y := by
  apply Over.OverMorphism.ext
  refine w404378 t B.X.hom ((Over.w _).trans (Over.w _).symm) fun s hs => ?_
  have hs' : s ≫ t = w894328 (RingHom.id w456366) := by rw [hs, w825405]
  have k : w302055 t (w047455 F) s hs' ≫ w639991 t h (x * y) =
      w302055 t (w047455 F) s hs' ≫
        (w639991 t h x * w639991 t h y) := by
    rw [MonObj.comp_mul, w568146 t h (w047455 K),
      w568146 t h (w047455 K),
      w568146 t h (w047455 K), w100129,
        w100129, w100129, MonObj.comp_mul]
    exact congrArg w765524.w361092 (φ.map_add _ _)
  exact congrArg CommaMorphism.left k

end Add

theorem w030086 (h : w480440 φ) (e : w456366 →+* Ω)
    (ha : e.comp (algebraMap K w456366) = a)
    (hb : e.comp (algebraMap F w456366) = b) (P Q : w765524 A a) :
    w191401 h e ha hb (P + Q) = w191401 h e ha hb P + w191401 h e ha hb Q := by
  let u : w510644 A ⟶ Spec (.of w456366) := pullback.snd _ _
  let t : pullback u u ⟶ Spec (.of w456366) := pullback.fst u u ≫ u
  have : IsLocallyNoetherian (w510644 A) := LocallyOfFiniteType.isLocallyNoetherian u
  have : IsIntegral (pullback u u) := inferInstance
  let x : Over.mk (t ≫ w894328 (algebraMap K w456366)) ⟶ A.X :=
    Over.homMk (pullback.fst u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition]; exact (Category.assoc _ _ _).symm))
  let y : Over.mk (t ≫ w894328 (algebraMap K w456366)) ⟶ A.X :=
    Over.homMk (pullback.snd u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ _) pullback.condition.symm))
  let s : Spec (.of Ω) ⟶ pullback u u := pullback.lift (w795208 e ha P) (w795208 e ha Q)
    ((w292820 _ _ _).trans (w292820 _ _ _).symm)
  have hs : s ≫ t = w894328 e := (pullback.lift_fst_assoc _ _ _ _).trans (w292820 _ _ _)
  have hx : w302055 t ha s hs ≫ x = P.w361092 :=
    Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans (w057494 _ _ _))
  have hy : w302055 t ha s hs ≫ y = Q.w361092 :=
    Over.OverMorphism.ext ((pullback.lift_snd_assoc _ _ _ _).trans (w057494 _ _ _))
  have k := congrArg (w302055 t hb s hs ≫ ·) (w299613 t h x y)
  simp only [MonObj.comp_mul, w568146 t h ha] at k
  rw [hx, hy] at k
  exact k

noncomputable def w736953 (h : w480440 φ) (e : w456366 →+* Ω)
    (ha : e.comp (algebraMap K w456366) = a)
    (hb : e.comp (algebraMap F w456366) = b) : w765524 A a →+ w765524 B b :=
  AddMonoidHom.mk' (w191401 h e ha hb) (w030086 h e ha hb)

theorem w683532 (h : w480440 φ) {e : w456366 →+* Ω}
    (ha : e.comp (algebraMap K w456366) = a)
    (hb : e.comp (algebraMap F w456366) = b) {a' : K →+* Ω'} {b' : F →+* Ω'} (ψ : Ω →+* Ω')
    (ha' : ψ.comp a = a') (hb' : ψ.comp b = b') {e' : w456366 →+* Ω'} (he : ψ.comp e = e')
    (ha'' : e'.comp (algebraMap K w456366) = a') (w549568 : e'.comp (algebraMap F w456366) = b')
      (P : w765524 A a) :
    w765524.w560990 B ψ hb' (w736953 h e ha hb P) = w736953 h e' ha'' w549568
      (w765524.w560990 A ψ ha' P) := by
  apply w765524.ext
  change w894328 ψ ≫ w795208 _ _ _ ≫ w552870 h = w795208 _ _ _ ≫ w552870 h
  rw [← Category.assoc]
  congr 1
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, w057494, w057494]; rfl
  · rw [Category.assoc, w292820, w292820, w261056, he]

theorem w757386 (h : w480440 φ) {e : w456366 →+* Ω}
    (ha : e.comp (algebraMap K w456366) = a)
    (hb : e.comp (algebraMap F w456366) = b) (P : w316265 A) :
    w736953 h e ha hb (w765524.w560990 A e ha P) = w765524.w560990 B e hb (φ P) := by
  rw [← w100129 h P]
  exact (w683532 h (w047455 K) (w047455 F) e ha hb
    rfl ha hb P).symm

noncomputable def w122784 (A : w667230 K) (g : w558530 K) :
    w510644 A ⟶ w510644 A :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ w894328
    (g.1 : w456366 →+* w456366)) (by
    rw [Category.assoc, w261056, w590157, pullback.condition])

theorem w367520 (g : w558530 K) {e e' : w456366 →+* Ω}
    (he : e.comp (g.1 : w456366 →+* w456366) = e')
    (ha : e.comp (algebraMap K w456366) = a) (ha' : e'.comp (algebraMap K w456366) = a)
      (P : w765524 A a) :
    w795208 e ha P ≫ w122784 A g = w795208 e' ha' P := by
  refine pullback.hom_ext ?_ ?_
  · rw [w122784, Category.assoc, pullback.lift_fst, w057494, w057494]
  · rw [w122784, Category.assoc, pullback.lift_snd, w292820_assoc, w292820,
      w261056, he]

theorem w194342 (h : w480440 φ) {g : w558530 K} {g' : w558530 F}
    (hg : g.1 = g'.1) (P : w316265 A) :
    w795208 (RingHom.id w456366) (w047455 K)
      (g • P) ≫ w122784 A g ≫ w552870 h = (g' • φ P).v036027 := by
  rw [← Category.assoc, w367520 g (e' :=
    g.1) rfl (w047455 K) (w590157 g)]
  exact congrArg w765524.v036027 ((w757386 h (w590157 g)
    (hg ▸ w590157 g') P).trans (by
    apply w765524.ext
    change w894328 _ ≫ _ = w894328 _ ≫ _
    rw [hg]))

theorem w367453 (h : w480440 φ) {g : w558530 K}
    {g' : w558530 F} (hg : g.1 = g'.1) :
    (w122784 A g ≫ w552870 h) ≫ B.X.hom = pullback.snd _ _ ≫ w894328
      (algebraMap F w456366) := by
  rw [Category.assoc, w782563, w122784, pullback.lift_snd_assoc,
    Category.assoc, w261056, hg,
    w590157]

end w403962.w864268

end

section
open w403962.v227629
namespace w403962.w864268

open CategoryTheory AlgebraicGeometry Limits MonObj MonoidalCategory CartesianMonoidalCategory
section
variable {K : w982096}

theorem w791457 (L : Type) [Field L] [Algebra K L] :
    IsReduced (TensorProduct K L w456366) := by
  refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B hB => ?_
  have := (Subalgebra.fg_iff_finiteType B).1 hB
  let _ : Field B := (Subalgebra.isField_of_algebraic B).toField
  have : Algebra.IsAlgebraic K B := .of_injective B.val Subtype.val_injective
  have : Algebra.FormallyUnramified K B := .of_isSeparable K B
  exact Algebra.FormallyUnramified.isReduced_of_field L _

instance : GeometricallyReduced (w894328 (algebraMap K w456366)) := by
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.2 fun L _ _ => ?_⟩
  have := w791457 (K := K) L
  exact isReduced_of_isOpenImmersion (pullbackSymmetry _ _ ≪≫ pullbackSpecIso K L w456366).hom

instance : Flat (w894328 (algebraMap K w456366)) := inferInstance

instance : Surjective (w894328 (algebraMap K w456366)) := inferInstance

theorem w014725 {Ω : Type} [Field Ω] {e e' : w456366 →+* Ω}
    (h : e.comp (algebraMap K w456366) = e'.comp (algebraMap K w456366)) :
    ∃ g : w558530 K, e.comp (g.1 : w456366 →+* w456366) = e' := by
  let _ : Algebra w456366 Ω := e.toAlgebra
  let φ : w456366 →ₐ[K] Ω := ⟨e', fun x => (RingHom.congr_fun h x).symm⟩
  exact ⟨⟨(φ.restrictNormal' w456366).toRingEquiv, fun z hz =>
    (φ.restrictNormal' w456366).commutes ⟨z, hz⟩⟩,
    RingHom.ext fun x => φ.restrictNormal_commutes w456366 x⟩

variable {A B : w667230 K} {φ : w316265 A →+ w316265 B}

theorem w325221 (h : w573247 φ) (g : w558530 K) :
    w122784 A g ≫ w552870 h.alg = w552870 h.alg :=
  w307366 ((w367453 h.alg rfl).trans
    (w782563 h.alg).symm) fun P => by
    rw [← smul_inv_smul g P, w194342 h.alg rfl,
      w487887, smul_inv_smul, ← h.smul,
      smul_inv_smul]

theorem w398651 (h : w573247 φ) {Ω : Type} [Field Ω]
    {a b : Spec (.of Ω) ⟶ w510644 A}
    (e : a ≫ pullback.fst _ _ = b ≫ pullback.fst _ _) :
      a ≫ w552870 h.alg = b ≫ w552870 h.alg := by
  obtain ⟨⟨e₁⟩, h₁⟩ := Spec.map_surjective (a ≫ pullback.snd _ _)
  obtain ⟨⟨e₂⟩, h₂⟩ := Spec.map_surjective (b ≫ pullback.snd _ _)
  change w894328 e₁ = _ at h₁
  change w894328 e₂ = _ at h₂
  obtain ⟨g, rfl⟩ := w014725 (K := K) (e := e₁) (e' := e₂) (by
    have : w894328 (e₁.comp (algebraMap K w456366)) = w894328
      (e₂.comp (algebraMap K w456366)) := by
      rw [← w261056, ← w261056, h₁, h₂, Category.assoc, Category.assoc,
        ← pullback.condition, reassoc_of% e]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this))
  have : b = a ≫ w122784 A g := pullback.hom_ext
    (by rw [w122784, Category.assoc, pullback.lift_fst, e])
    (by rw [w122784, Category.assoc, pullback.lift_snd, ← h₂, ← Category.assoc, ← h₁,
      w261056])
  rw [this, Category.assoc, w325221 h]

theorem w682004 {u v : A.X ⟶ B.X} (h : ∀ P : w316265 A,
    P.w361092 ≫ u = P.w361092 ≫ v) : u = v := by
  apply Over.OverMorphism.ext
  rw [← cancel_epi (pullback.fst A.X.hom (w894328 (algebraMap K w456366)))]
  refine w307366 (by rw [Category.assoc, Category.assoc, Over.w, Over.w]) fun P => ?_
  rw [w057494_assoc, w057494_assoc]
  exact congrArg CommaMorphism.left (h P)

theorem w656545 (h : w573247 φ) :
    ∃ f : A.X ⟶ B.X, ∀ P, (φ P).w361092 = P.w361092 ≫ f := by
  let p := pullback.fst A.X.hom (w894328 (algebraMap K w456366))
  have : IsLocallyNoetherian (w510644 A) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd A.X.hom
      (w894328 (algebraMap K w456366)))
  have k : pullback.fst p p ≫ w552870 h.alg = pullback.snd p p ≫ w552870 h.alg :=
    ext_of_fromSpecResidueField_eq _ _ B.X.hom Set.univ dense_univ
      (fun x _ => by
        rw [← Category.assoc, ← Category.assoc]
        exact w398651 h (Ω := (pullback p p).residueField x) (by
          rw [Category.assoc, Category.assoc, pullback.condition]))
      (by rw [Category.assoc, Category.assoc, w782563, ← pullback.condition,
        pullback.condition_assoc])
  let f := EffectiveEpi.desc p (w552870 h.alg) fun a b e => by
    rw [← pullback.lift_fst a b e, Category.assoc, k, pullback.lift_snd_assoc]
  have hf : p ≫ f = w552870 h.alg := EffectiveEpi.fac _ _ _
  refine ⟨Over.homMk f (by
    rw [← cancel_epi p, reassoc_of% hf, w782563, pullback.condition]),
    fun P => Over.OverMorphism.ext ?_⟩
  change (φ P).v036027 = P.v036027 ≫ f
  rw [← w487887 h.alg, ← hf, w057494_assoc]

end

end w403962.w864268

end

section
open w403962.v227629
namespace w403962.w864268

open CategoryTheory AlgebraicGeometry Limits
open scoped TensorProduct
variable {K : w982096} {A B : w667230 K}

theorem w578185 (g : w558530 K) :
    w894328 (g.1 : w456366 →+* w456366) ≫ w894328
      (algebraMap K w456366) = w894328 (algebraMap K w456366) := by
  rw [w261056, w590157]

noncomputable def w254588 (A : w667230 K) (g : w558530 K) :
    pullback A.X.hom (w894328 (algebraMap K w456366)) ⟶ pullback A.X.hom
      (w894328 (algebraMap K w456366)) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ w894328
    (g.1 : w456366 →+* w456366)) (by
    rw [Category.assoc, w578185, pullback.condition])

noncomputable def w943070 (P : w316265 A) :
    Spec (.of w456366) ⟶ pullback A.X.hom (w894328 (algebraMap K w456366)) :=
  pullback.lift P.v036027 (𝟙 _) ((w009796 P).trans (Category.id_comp _).symm)

theorem w555366 (g : w558530 K) (P : w316265 A) :
    w943070 (g • P) ≫ w254588 A g = w894328 (g.1 : w456366 →+* w456366) ≫
      w943070 P := by
  apply pullback.hom_ext
  · simp only [w254588, w943070, Category.assoc, pullback.lift_fst]
    rfl
  · simp only [w254588, w943070, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc,
      Category.id_comp, Category.comp_id]

theorem w765547 {φ : w316265 A →+ w316265 B} (h : w480440 φ)
    (g : w558530 K) :
    w480440 ((DistribSMul.toAddMonoidHom (w316265 B) g).comp
      (φ.comp (DistribSMul.toAddMonoidHom (w316265 A) g⁻¹))) := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨w254588 A g ≫ f, ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf, w254588, pullback.lift_snd_assoc, Category.assoc,
      w578185]
  · obtain rfl : s = w943070 (g • g⁻¹ • P) := pullback.hom_ext
      (by rw [h₁, smul_inv_smul, w943070, pullback.lift_fst]) (by
        rw [h₂, w943070, pullback.lift_snd])
    rw [← Category.assoc, w555366, Category.assoc,
      ← h _ (w943070 (g⁻¹ • P)) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)]
    rfl

end w403962.w864268

end
