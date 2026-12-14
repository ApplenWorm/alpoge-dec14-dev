import P.M06462
import P.M97962
import P.M97660
import P.M79121
import P.M74934
import P.M12958
import P.M18569
import P.M29018
import P.M13168
import P.M74613
import P.M69450

namespace v790910

open w217432 CategoryTheory AlgebraicGeometry Limits MonObj MonoidalCategory CartesianMonoidalCategory
namespace w671985

variable {K : w870640}

theorem w500364 (L : Type) [Field L] [Algebra K L] : IsReduced (TensorProduct K L w340002) := by
  refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B hB => ?_
  have := (Subalgebra.fg_iff_finiteType B).1 hB
  let _ : Field B := (Subalgebra.isField_of_algebraic B).toField
  have : Algebra.IsAlgebraic K B := .of_injective B.val Subtype.val_injective
  have : Algebra.FormallyUnramified K B := .of_isSeparable K B
  exact Algebra.FormallyUnramified.isReduced_of_field L _

instance : GeometricallyReduced (w756521 (algebraMap K w340002)) := by
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.2 fun L _ _ => ?_⟩
  have := w500364 (K := K) L
  exact isReduced_of_isOpenImmersion (pullbackSymmetry _ _ ≪≫ pullbackSpecIso K L w340002).hom

instance : Flat (w756521 (algebraMap K w340002)) := inferInstance

instance : Surjective (w756521 (algebraMap K w340002)) := inferInstance

theorem w240783 {Ω : Type} [Field Ω] {e e' : w340002 →+* Ω}
    (h : e.comp (algebraMap K w340002) = e'.comp (algebraMap K w340002)) :
    ∃ g : v419327 K, e.comp (g.1 : w340002 →+* w340002) = e' := by
  let _ : Algebra w340002 Ω := e.toAlgebra
  let φ : w340002 →ₐ[K] Ω := ⟨e', fun x => (RingHom.congr_fun h x).symm⟩
  exact ⟨⟨(φ.restrictNormal' w340002).toRingEquiv, fun z hz => (φ.restrictNormal' w340002).commutes ⟨z, hz⟩⟩,
    RingHom.ext fun x => φ.restrictNormal_commutes w340002 x⟩

variable {A B : w589644 K} {φ : w207321 A →+ w207321 B}

theorem w713690 (h : w501307 φ) (g : v419327 K) : w588463.w731930 A g ≫ w588463.v207258 h.alg = w588463.v207258 h.alg :=
  w588463.w962062 ((w588463.w914332 h.alg rfl).trans (w588463.w832917 h.alg).symm) fun P => by
    rw [← smul_inv_smul g P, w588463.w294526 h.alg rfl, w588463.w886410, smul_inv_smul, ← h.smul,
      smul_inv_smul]

theorem v772921 (h : w501307 φ) {Ω : Type} [Field Ω] {a b : Spec (.of Ω) ⟶ w588463.w199037 A}
    (e : a ≫ pullback.fst _ _ = b ≫ pullback.fst _ _) : a ≫ w588463.v207258 h.alg = b ≫ w588463.v207258 h.alg := by
  obtain ⟨⟨e₁⟩, h₁⟩ := Spec.map_surjective (a ≫ pullback.snd _ _)
  obtain ⟨⟨e₂⟩, h₂⟩ := Spec.map_surjective (b ≫ pullback.snd _ _)
  change w756521 e₁ = _ at h₁
  change w756521 e₂ = _ at h₂
  obtain ⟨g, rfl⟩ := w240783 (K := K) (e := e₁) (e' := e₂) (by
    have : w756521 (e₁.comp (algebraMap K w340002)) = w756521 (e₂.comp (algebraMap K w340002)) := by
      rw [← v739701.w463656, ← v739701.w463656, h₁, h₂, Category.assoc, Category.assoc,
        ← pullback.condition, reassoc_of% e]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this))
  have : b = a ≫ w588463.w731930 A g := pullback.hom_ext
    (by rw [w588463.w731930, Category.assoc, pullback.lift_fst, e])
    (by rw [w588463.w731930, Category.assoc, pullback.lift_snd, ← h₂, ← Category.assoc, ← h₁,
      v739701.w463656])
  rw [this, Category.assoc, w713690 h]

theorem v849161 {u v : A.X ⟶ B.X} (h : ∀ P : w207321 A, P.hom ≫ u = P.hom ≫ v) : u = v := by
  apply Over.OverMorphism.ext
  rw [← cancel_epi (pullback.fst A.X.hom (w756521 (algebraMap K w340002)))]
  refine w588463.w962062 (by rw [Category.assoc, Category.assoc, Over.w, Over.w]) fun P => ?_
  rw [w588463.w042697_assoc, w588463.w042697_assoc]
  exact congrArg CommaMorphism.left (h P)

theorem w362751 (h : w501307 φ) : ∃ f : A.X ⟶ B.X, ∀ P, (φ P).hom = P.hom ≫ f := by
  let p := pullback.fst A.X.hom (w756521 (algebraMap K w340002))
  have : IsLocallyNoetherian (w588463.w199037 A) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd A.X.hom (w756521 (algebraMap K w340002)))
  have k : pullback.fst p p ≫ w588463.v207258 h.alg = pullback.snd p p ≫ w588463.v207258 h.alg :=
    ext_of_fromSpecResidueField_eq _ _ B.X.hom Set.univ dense_univ
      (fun x _ => by
        rw [← Category.assoc, ← Category.assoc]
        exact v772921 h (Ω := (pullback p p).residueField x) (by
          rw [Category.assoc, Category.assoc, pullback.condition]))
      (by rw [Category.assoc, Category.assoc, w588463.w832917, ← pullback.condition,
        pullback.condition_assoc])
  let f := EffectiveEpi.desc p (w588463.v207258 h.alg) fun a b e => by
    rw [← pullback.lift_fst a b e, Category.assoc, k, pullback.lift_snd_assoc]
  have hf : p ≫ f = w588463.v207258 h.alg := EffectiveEpi.fac _ _ _
  refine ⟨Over.homMk f (by rw [← cancel_epi p, reassoc_of% hf, w588463.w832917, pullback.condition]),
    fun P => Over.OverMorphism.ext ?_⟩
  change (φ P).v207258 = P.v207258 ≫ f
  rw [← w588463.w886410 h.alg, ← hf, w588463.w042697_assoc]

end w671985

end v790910
