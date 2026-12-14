import Mathlib
import R.M08729
import R.M24582
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

def w278268 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
    D.toScheme ⟶ w776099 k (ULift.{u, 0} (Fin M ⊕ Fin q)) :=
  AffineSpace.homOfVector
    (D.ι ≫ w643991 k (ULift.{u, 0} (Fin M ⊕ Fin n)))
    (fun i =>
      Sum.elim
        (fun a : Fin M =>
          (ConcreteCategory.hom (Scheme.Hom.appTop D.ι))
            (AffineSpace.coord (Spec (CommRingCat.of k))
              (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n))))
        (fun j : Fin q => (ConcreteCategory.hom (Scheme.Hom.appTop D.ι)) (F j))
        i.down)

theorem w813474 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
    w278268 k M n q F D =
      AffineSpace.homOfVector
        (D.ι ≫ w643991 k (ULift.{u, 0} (Fin M ⊕ Fin n)))
        (fun i =>
          Sum.elim
            (fun a : Fin M =>
              (ConcreteCategory.hom (Scheme.Hom.appTop D.ι))
                (AffineSpace.coord (Spec (CommRingCat.of k))
                  (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n))))
            (fun j : Fin q => (ConcreteCategory.hom (Scheme.Hom.appTop D.ι)) (F j))
            i.down) :=
  rfl

theorem w869217 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
    w278268 k M n q F D ≫ w643991 k (ULift.{u, 0} (Fin M ⊕ Fin q)) =
      D.ι ≫ w643991 k (ULift.{u, 0} (Fin M ⊕ Fin n)) := by
  simp [w278268]

theorem w538367 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) (a : Fin M) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (w278268 k M n q F D)))
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin q))) =
      (ConcreteCategory.hom (Scheme.Hom.appTop D.ι))
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n))) := by
  simp [w278268]

theorem w638189 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) (j : Fin q) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (w278268 k M n q F D)))
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inr j) : ULift.{u, 0} (Fin M ⊕ Fin q))) =
      (ConcreteCategory.hom (Scheme.Hom.appTop D.ι)) (F j) := by
  simp [w278268]

def w770631 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X Y A : Scheme.{u})
    (w043532 : X ⟶ Spec (CommRingCat.of k)) (w864074 : Y ⟶ Spec (CommRingCat.of k))
    (w191004 : A ⟶ Spec (CommRingCat.of k)) [IsAffine A] [Smooth w191004]
    [LocallyOfFiniteType w191004] [QuasiCompact w191004]
    (i : X ⟶ A) [IsClosedImmersion i], i ≫ w191004 = w043532 →
    ∀ (M : ℕ) (ρ : A ⟶ w776099 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ],
      ρ ≫ w643991 k (ULift.{u, 0} (Fin M)) = w191004 →
    ∀ (r : ℕ) (h : Y ⟶ X) [SmoothOfRelativeDimension r h], h ≫ w043532 = w864074 →
    ∀ y : Y,
      ∃ (V : Y.Opens) (_ : y ∈ V) (_ : IsAffineOpen V)
        (A' : Scheme.{u}) (w250143 : A' ⟶ Spec (CommRingCat.of k)),
        IsAffine A' ∧ Smooth w250143 ∧ LocallyOfFiniteType w250143 ∧ QuasiCompact w250143 ∧
        ∃ g : A' ⟶ A, Smooth g ∧ g ≫ w191004 = w250143 ∧
          ∃ j : V.toScheme ⟶ A', IsClosedImmersion j ∧
            IsPullback j (V.ι ≫ h) g i ∧
            ∃ (n q : ℕ), n = q + r ∧
              ∃ σ : A' ⟶ w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n)),
                IsClosedImmersion σ ∧
                σ ≫ w211490 k M n = g ≫ ρ ∧
                ∃ (F : Fin q →
                    ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj
                      (Opposite.op ⊤)))
                  (Δ : ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj
                      (Opposite.op ⊤))),
                  RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop σ)) =
                      Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appTop (w211490 k M n)))
                        (RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop ρ))) ⊔
                      Ideal.span (Set.range F) ∧
                  σ ⁻¹ᵁ ((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ) = ⊤ ∧
                  Smooth (w278268 k M n q F
                    ((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ))

end w947660

end
