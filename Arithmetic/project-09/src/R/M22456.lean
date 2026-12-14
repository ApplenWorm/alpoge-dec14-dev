import Mathlib
import R.M08729
import R.M59985

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

def w467790 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X Y A : Scheme.{u})
    (w043532 : X ⟶ Spec (CommRingCat.of k)) (w864074 : Y ⟶ Spec (CommRingCat.of k))
    (w191004 : A ⟶ Spec (CommRingCat.of k)) [IsAffine A] [Smooth w191004]
    [LocallyOfFiniteType w191004] [QuasiCompact w191004]
    (i : X ⟶ A) [IsClosedImmersion i], i ≫ w191004 = w043532 →
    ∀ (M c : ℕ) (ρ : A ⟶ w776099 k (ULift.{u} (Fin M))) [IsClosedImmersion ρ],
      ρ ≫ w643991 k (ULift.{u} (Fin M)) = w191004 →
      w368123 (w643991 k (ULift.{u} (Fin M))) ρ c →
    ∀ (r : ℕ) (h : Y ⟶ X) [SmoothOfRelativeDimension r h], h ≫ w043532 = w864074 →
    ∀ y : Y,
      ∃ (V : Y.Opens) (_ : y ∈ V) (_ : IsAffineOpen V)
        (A' : Scheme.{u}) (w250143 : A' ⟶ Spec (CommRingCat.of k)),
        IsAffine A' ∧ Smooth w250143 ∧ LocallyOfFiniteType w250143 ∧ QuasiCompact w250143 ∧
        ∃ g : A' ⟶ A, Smooth g ∧ g ≫ w191004 = w250143 ∧
          ∃ j : V.toScheme ⟶ A', IsClosedImmersion j ∧
            IsPullback j (V.ι ≫ h) g i ∧
            ∃ N₀ : ℕ, r ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
              ∃ σ : A' ⟶ w776099 k (ULift.{u} (Fin (M + N))),
                IsClosedImmersion σ ∧
                σ ≫ w643991 k (ULift.{u} (Fin (M + N))) = w250143 ∧
                w368123
                  (w643991 k (ULift.{u} (Fin (M + N)))) σ (c + (N - r))

end w947660

end
