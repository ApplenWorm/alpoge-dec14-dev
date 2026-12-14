import Mathlib
import R.M88175

namespace w947660
namespace w165449

open MvPolynomial

section w014498

variable (k : Type*) [CommRing k] (ι κ : Type*)

@[reducible] noncomputable def w603506 :
    Algebra (MvPolynomial ι k) (MvPolynomial (ι ⊕ κ) k) :=
  (MvPolynomial.rename (Sum.inl : ι → ι ⊕ κ) :
      MvPolynomial ι k →ₐ[k] MvPolynomial (ι ⊕ κ) k).toRingHom.toAlgebra

attribute [local instance] w603506

theorem w071458 :
    IsScalarTower k (MvPolynomial ι k) (MvPolynomial (ι ⊕ κ) k) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    simp [RingHom.algebraMap_toAlgebra, MvPolynomial.algebraMap_eq]

noncomputable def w156134 :
    MvPolynomial (ι ⊕ κ) k →ₐ[k] MvPolynomial κ (MvPolynomial ι k) :=
  aeval (Sum.elim (fun i : ι => (C (X i) : MvPolynomial κ (MvPolynomial ι k)))
    (fun j : κ => (X j : MvPolynomial κ (MvPolynomial ι k))))

@[reducible] noncomputable def w483148 :
    Algebra (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k)) :=
  (w156134 k ι κ).toRingHom.toAlgebra

end w014498

section w118165

variable (k : Type*) [CommRing k] (ι κ : Type*)

private noncomputable def w810292 :
    MvPolynomial κ (MvPolynomial ι k) →+* MvPolynomial (ι ⊕ κ) k :=
  eval₂Hom (eval₂Hom (C : k →+* MvPolynomial (ι ⊕ κ) k)
      (fun i : ι => (X (Sum.inl i) : MvPolynomial (ι ⊕ κ) k)))
    (fun j : κ => (X (Sum.inr j) : MvPolynomial (ι ⊕ κ) k))

private theorem w369925 (a : k) :
    w810292 k ι κ (C (C a)) = C a := by
  simp [w810292]

private theorem w005439 (i : ι) :
    w810292 k ι κ (C (X i)) = X (Sum.inl i) := by
  simp [w810292]

private theorem w401145 (j : κ) :
    w810292 k ι κ (X j) = X (Sum.inr j) := by
  simp [w810292]

private theorem w907000 (a : k) :
    w156134 k ι κ (C a) = C (C a) := by
  simp only [w156134, MvPolynomial.aeval_C]
  rfl

private theorem w855282 (i : ι) :
    w156134 k ι κ (X (Sum.inl i)) = C (X i) := by
  simp [w156134]

private theorem w605839 (j : κ) :
    w156134 k ι κ (X (Sum.inr j)) = X j := by
  simp [w156134]

private theorem w239310 (p : MvPolynomial (ι ⊕ κ) k) :
    w810292 k ι κ (w156134 k ι κ p) = p := by
  induction p using MvPolynomial.induction_on
  next a => rw [w907000, w369925]
  next q r hq hr => simp only [map_add, hq, hr]
  next q v hq =>
    rcases v with i | j
    · simp only [map_mul, hq, w855282, w005439]
    · simp only [map_mul, hq, w605839, w401145]

private theorem w805238 (r : MvPolynomial ι k) :
    w156134 k ι κ (w810292 k ι κ (C r)) = C r := by
  induction r using MvPolynomial.induction_on
  next a => rw [w369925, w907000]
  next p q hp hq => simp only [map_add, hp, hq]
  next p i hp => simp only [map_mul, hp, w005439, w855282]

private theorem w971933 (q : MvPolynomial κ (MvPolynomial ι k)) :
    w156134 k ι κ (w810292 k ι κ q) = q := by
  induction q using MvPolynomial.induction_on
  next r => exact w805238 k ι κ r
  next p p' hp hp' => simp only [map_add, hp, hp']
  next p j hp => simp only [map_mul, hp, w401145, w605839]

private theorem w333212 :
    Function.Bijective (w156134 k ι κ) := by
  constructor
  · exact Function.LeftInverse.injective (w239310 k ι κ)
  · exact fun q => ⟨w810292 k ι κ q, w971933 k ι κ q⟩

attribute [local instance] w483148

private theorem w530181 :
    Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k)) := by
  have hb : Function.Bijective
      (algebraMap (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k))) :=
    w333212 k ι κ
  exact Algebra.FormallyEtale.of_equiv
    (AlgEquiv.ofBijective
      (Algebra.ofId (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k))) hb)

end w118165

section w554388

variable (k : Type*) [CommRing k] (ι κ : Type*) (S : Type*) [CommRing S]
  [Algebra (MvPolynomial ι k) S]

@[reducible] noncomputable def w813174 :
    Algebra (MvPolynomial κ (MvPolynomial ι k)) (MvPolynomial κ S) :=
  (MvPolynomial.map (algebraMap (MvPolynomial ι k) S)).toAlgebra

attribute [local instance] w813174

theorem w631256 (p : MvPolynomial κ (MvPolynomial ι k)) :
    algebraMap (MvPolynomial κ (MvPolynomial ι k)) (MvPolynomial κ S) p
      = MvPolynomial.map (algebraMap (MvPolynomial ι k) S) p := rfl

end w554388

section w909612

universe u v

private theorem w975782 (R : Type u) [CommRing R] (A : Type v) [CommRing A]
    [Algebra R A] [Algebra.FormallyEtale R A] (σ : Type*) :
    @Algebra.FormallyEtale (MvPolynomial σ R) (MvPolynomial σ A) _ _
      (RingHom.toAlgebra (MvPolynomial.map (algebraMap R A))) := by
  let : Algebra (MvPolynomial σ R) (MvPolynomial σ A) :=
    RingHom.toAlgebra (MvPolynomial.map (algebraMap R A))
  have : Algebra.FormallyEtale (MvPolynomial σ R)
      (TensorProduct R (MvPolynomial σ R) A) := inferInstance
  have e : TensorProduct R (MvPolynomial σ R) A ≃ₐ[MvPolynomial σ R] MvPolynomial σ A :=
    AlgEquiv.ofRingEquiv
      (f := (Algebra.TensorProduct.comm R (MvPolynomial σ R) A).toRingEquiv.trans
        (MvPolynomial.algebraTensorAlgEquiv R A).toRingEquiv)
      (fun p => by
        have hp : algebraMap (MvPolynomial σ R) (TensorProduct R (MvPolynomial σ R) A) p
            = p ⊗ₜ[R] (1 : A) := rfl
        have hq : algebraMap (MvPolynomial σ R) (MvPolynomial σ A) p
            = MvPolynomial.map (algebraMap R A) p := rfl
        rw [hp, hq]
        simp)
  exact Algebra.FormallyEtale.of_equiv e

end w909612

section w806029

variable (k : Type*) [CommRing k] (ι κ : Type*) (S : Type*) [CommRing S]
  [Algebra (MvPolynomial ι k) S] [Algebra k S]

noncomputable def w290470 : MvPolynomial (ι ⊕ κ) k →ₐ[k] MvPolynomial κ S :=
  aeval (Sum.elim (fun i : ι => (C (v724479 k ι S i) : MvPolynomial κ S))
    (fun j : κ => (X j : MvPolynomial κ S)))

@[reducible] noncomputable def w798726 :
    Algebra (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) :=
  (w290470 k ι κ S).toRingHom.toAlgebra

attribute [local instance] w798726
attribute [local instance] w483148
attribute [local instance] w813174

theorem w185454 :
    IsScalarTower k (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) :=
  IsScalarTower.of_algebraMap_eq fun x => ((w290470 k ι κ S).commutes x).symm

theorem w085349 (p : MvPolynomial (ι ⊕ κ) k) :
    algebraMap (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) p = w290470 k ι κ S p := rfl

@[simp] theorem w484036 (i : ι) :
    algebraMap (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) (X (Sum.inl i))
      = C (v724479 k ι S i) := by
  simp [w085349, w290470]

@[simp] theorem w444457 (j : κ) :
    algebraMap (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) (X (Sum.inr j))
      = (X j : MvPolynomial κ S) := by
  simp [w085349, w290470]

@[simp] theorem w066355 (i : ι) :
    v724479 k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inl i) = C (v724479 k ι S i) :=
  (w581783 k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inl i)).trans (w484036 k ι κ S i)

theorem w247308 (i : ι) :
    v724479 k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inl i)
      = algebraMap S (MvPolynomial κ S) (v724479 k ι S i) := by
  rw [MvPolynomial.algebraMap_eq]
  exact w066355 k ι κ S i

@[simp] theorem w208153 (j : κ) :
    v724479 k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inr j) = (X j : MvPolynomial κ S) :=
  (w581783 k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inr j)).trans (w444457 k ι κ S j)

private theorem w305442 (p : MvPolynomial (ι ⊕ κ) k) :
    algebraMap (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k)) p
      = w156134 k ι κ p := rfl

theorem w908614 [IsScalarTower k (MvPolynomial ι k) S] :
    IsScalarTower k (MvPolynomial κ (MvPolynomial ι k)) (MvPolynomial κ S) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    have h1 : algebraMap k (MvPolynomial κ (MvPolynomial ι k)) x
        = C (algebraMap k (MvPolynomial ι k) x) := rfl
    have h2 : algebraMap k (MvPolynomial κ S) x = C (algebraMap k S x) := rfl
    rw [h2, h1, w631256, MvPolynomial.map_C,
      IsScalarTower.algebraMap_apply k (MvPolynomial ι k) S]

theorem w176715 [IsScalarTower k (MvPolynomial ι k) S] :
    IsScalarTower (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k))
      (MvPolynomial κ S) := by
  have := w908614 k ι κ S
  refine IsScalarTower.of_algebraMap_eq' ?_
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun v => ?_)
  · simp only [w085349, RingHom.comp_apply, w305442,
      w290470, w156134, MvPolynomial.aeval_C]
    exact IsScalarTower.algebraMap_apply k (MvPolynomial κ (MvPolynomial ι k)) (MvPolynomial κ S) r
  · rcases v with i | j <;>
      simp [RingHom.comp_apply, w085349, w305442,
        w290470, w156134, w631256, w581783]

theorem w866563 [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S] :
    Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) := by
  have := w908614 k ι κ S
  have := w176715 k ι κ S
  have h1 : Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k)
      (MvPolynomial κ (MvPolynomial ι k)) := w530181 k ι κ
  have h2 : Algebra.FormallyEtale (MvPolynomial κ (MvPolynomial ι k)) (MvPolynomial κ S) :=
    w975782 (MvPolynomial ι k) S κ
  exact Algebra.FormallyEtale.comp (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ (MvPolynomial ι k))
    (MvPolynomial κ S)

variable (T : Type*) [CommRing T]

theorem w842631 [Algebra S T] [Algebra (MvPolynomial κ S) T]
    [IsScalarTower S (MvPolynomial κ S) T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) T] (i : ι) :
    algebraMap S T (v724479 k ι S i) = v724479 k (ι ⊕ κ) T (Sum.inl i) := by
  rw [w581783 k (ι ⊕ κ) T (Sum.inl i),
    IsScalarTower.algebraMap_apply (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) T,
    ← w581783 k (ι ⊕ κ) (MvPolynomial κ S) (Sum.inl i),
    w247308 k ι κ S i,
    ← IsScalarTower.algebraMap_apply S (MvPolynomial κ S) T]

theorem w858315 [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra (MvPolynomial κ S) T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) T]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial κ S) T] :
    Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) T := by
  have := w866563 k ι κ S
  exact Algebra.FormallyEtale.comp (MvPolynomial (ι ⊕ κ) k) (MvPolynomial κ S) T

end w806029

end w165449
end w947660
