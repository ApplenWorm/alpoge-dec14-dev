import P.M17601
import P.M41704
import P.M60010
import P.M94952

noncomputable section

namespace w439130.w611278.Dual.w492558

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory NumberField MonObj

variable {K : Type} [Field K]

theorem w246976 (A B : Over (Spec (.of K))) [IsProper A.hom] [GeometricallyIntegral A.hom]
    [IsProper B.hom] [GeometricallyIntegral B.hom] : GeometricallyIntegral (A ⊗ B).hom := by
  change GeometricallyIntegral (pullback.fst A.hom B.hom ≫ A.hom)
  refine ⟨fun L _ x Z p q h => ?_⟩
  have : IsIntegral (pullback A.hom x) := GeometricallyIntegral.geometrically_isIntegral (f := A.hom) x
    (pullback.fst A.hom x) (pullback.snd A.hom x) (IsPullback.of_hasPullback _ _)
  have : IsLocallyNoetherian (pullback A.hom x) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd A.hom x)
  exact IsIntegral.of_isIso ((pullbackRightPullbackFstIso A.hom x (pullback.fst A.hom B.hom)).hom ≫ h.isoPullback.inv)

abbrev v227210 (A B : w864268 K) : w864268 K where
  toOver := A.toOver ⊗ B.toOver
  grp := inferInstance
  proper := inferInstanceAs (IsProper (pullback.fst A.toOver.hom B.toOver.hom ≫ A.toOver.hom))
  integral := w246976 _ _

def w522409 (A B : w864268 K) {R : Type} [CommRing R] (i : K →+* R) :
    (v227210 A B).v566686 i ≃+ A.v566686 i × B.v566686 i where
  toFun P := (Additive.ofMul (Additive.toMul P ≫ fst _ _), Additive.ofMul (Additive.toMul P ≫ snd _ _))
  invFun P := Additive.ofMul (lift (Additive.toMul P.1) (Additive.toMul P.2))
  left_inv P := congrArg Additive.ofMul (lift_comp_fst_snd (Additive.toMul P))
  right_inv P := Prod.ext (congrArg Additive.ofMul (lift_fst _ _)) (congrArg Additive.ofMul (lift_snd _ _))
  map_add' P Q := Prod.ext
    (congrArg Additive.ofMul (MonObj.mul_comp (Additive.toMul P) (Additive.toMul Q) (fst _ _)))
    (congrArg Additive.ofMul (MonObj.mul_comp (Additive.toMul P) (Additive.toMul Q) (snd _ _)))

private theorem w710679 {G H₁ H₂ : Type} [AddCommGroup G] [AddCommGroup H₁] [AddCommGroup H₂]
    (e : G ≃+ H₁ × H₂) (n : ℕ) : Nat.card (nsmulAddMonoidHom (α := G) n).ker =
      Nat.card (nsmulAddMonoidHom (α := H₁) n).ker * Nat.card (nsmulAddMonoidHom (α := H₂) n).ker := by
  have mem : ∀ {H : Type} [AddCommGroup H] (y : H), y ∈ (nsmulAddMonoidHom (α := H) n).ker ↔ n • y = 0 :=
    fun y => by rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
  have key (x : G) : n • x = 0 ↔ n • e x = 0 := by rw [← map_nsmul, AddEquivClass.map_eq_zero_iff]
  rw [← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun x => (⟨(e x).1, (mem _).2 (congrArg Prod.fst ((key x).1 ((mem _).1 x.2)))⟩,
        ⟨(e x).2, (mem _).2 (congrArg Prod.snd ((key x).1 ((mem _).1 x.2)))⟩)
      invFun := fun y => ⟨e.symm (y.1.1, y.2.1), (mem _).2 ((key _).2 (by
        rw [AddEquiv.apply_symm_apply]
        exact Prod.ext ((mem _).1 y.1.2) ((mem _).1 y.2.2)))⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => by ext <;> simp }

private def w243876 (A : w864268 K) : w217432.w589644 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩

theorem w063600 {K : w807688.w870640} (A B : w864268 K) : (v227210 A B).dim = A.dim + B.dim := by
  have T := v790910.w491231 w123946.v490912
  let i := algebraMap K (AlgebraicClosure ℚ)
  have hA : Nat.card (nsmulAddMonoidHom (α := A.v566686 i) 2).ker = 2 ^ (2 * A.dim) :=
    T K (w243876 A) (AlgebraicClosure ℚ) i 2 two_ne_zero
  have hB : Nat.card (nsmulAddMonoidHom (α := B.v566686 i) 2).ker = 2 ^ (2 * B.dim) :=
    T K (w243876 B) (AlgebraicClosure ℚ) i 2 two_ne_zero
  have hC : Nat.card (nsmulAddMonoidHom (α := (v227210 A B).v566686 i) 2).ker = 2 ^ (2 * (v227210 A B).dim) :=
    T K (w243876 (v227210 A B)) (AlgebraicClosure ℚ) i 2 two_ne_zero
  have e : 2 ^ (2 * (v227210 A B).dim) = 2 ^ (2 * (A.dim + B.dim)) := by
    rw [← hC, w710679 (w522409 A B i), hA, hB, ← pow_add, mul_add]
  have := Nat.pow_right_injective (le_refl 2) e
  omega

theorem w745530 [NumberField K] {A B : w864268 K} (hA : w531524 A)
    (hB : w531524 B) : w531524 (v227210 A B) := by
  obtain ⟨w608092, w191004⟩ := hA
  obtain ⟨w810286, pB⟩ := hB
  have := w608092.smooth
  have := w810286.smooth
  have := w608092.separated
  have := w810286.separated
  have := w608092.w004176
  have := w810286.w004176
  have w362677 : A.toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) = w608092.w630204 ≫ w608092.hom :=
    w608092.isPullback.w.symm
  have w812121 : B.toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) = w810286.w630204 ≫ w810286.hom :=
    w810286.isPullback.w.symm
  have s : IsPullback (pullback.snd A.toOver.hom B.toOver.hom ≫ w810286.w630204) (pullback.fst A.toOver.hom B.toOver.hom)
      w810286.hom (w608092.w630204 ≫ w608092.hom) := by
    have := (IsPullback.of_hasPullback A.toOver.hom B.toOver.hom).flip.paste_horiz w810286.isPullback
    rwa [w362677] at this
  have top : IsPullback (pullback.map _ _ _ _ w608092.w630204 w810286.w630204 _ w362677 w812121)
      (pullback.fst A.toOver.hom B.toOver.hom) (pullback.fst w608092.hom w810286.hom) w608092.w630204 :=
    IsPullback.of_right (by
      rw [show pullback.map _ _ _ _ w608092.w630204 w810286.w630204 _ w362677 w812121 ≫ pullback.snd w608092.hom w810286.hom =
        pullback.snd A.toOver.hom B.toOver.hom ≫ w810286.w630204 from pullback.lift_snd _ _ _]
      exact s) (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback w608092.hom w810286.hom).flip
  exact ⟨{ left := pullback w608092.hom w810286.hom
           hom := pullback.fst w608092.hom w810286.hom ≫ w608092.hom
           smooth := inferInstance
           separated := inferInstance
           w004176 := inferInstance
           w630204 := pullback.map _ _ _ _ w608092.w630204 w810286.w630204 _ w362677 w812121
           isPullback := top.paste_vert w608092.isPullback }, inferInstanceAs (IsProper (pullback.fst w608092.hom w810286.hom ≫ w608092.hom))⟩

theorem w339363 : (w681870.w053553 K).dim = 0 := by
  change ((topologicalKrullDim (PrimeSpectrum K)).unbotD 0).toNat = 0
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]
  rfl

end w492558

open CategoryTheory AlgebraicGeometry NumberField in
theorem w968857 : w492558 := fun K _ =>
  ⟨⟨w681870.w053553 K, w492558.w339363, w681870.w354542 K (𝓞 K),
    inferInstanceAs (IsProper (𝟙 (Spec (.of (𝓞 K)))))⟩,
    fun A B hA hB => ⟨w492558.v227210 A B, w492558.w063600 A B, w492558.w745530 hA hB⟩⟩

end w439130.w611278.Dual
