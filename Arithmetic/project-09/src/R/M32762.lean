import Mathlib
import R.M94334
import R.M61719
import R.M86516
import R.M97060
import R.M12063
import R.M42062
import R.M21731
import R.M01475
import R.M20159
import R.M31313
import R.M95276

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace w947660

namespace w716446

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of k)}

private theorem w591527 (G : w716446 k Y p) {A' : Scheme.{u}}
    (q : A' ⟶ Spec (CommRingCat.of k)) (τ : G.w210473 ⟶ A')
    (hτ : τ ≫ q = G.w398194) :
    (G.emb ≫ τ) ≫ q = p := by
  rw [Category.assoc, hτ, G.comp_eq]

def v643155 (G : w716446 k Y p) (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.w210473 ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.w398194)
    (w441061 : w378854 (G.emb ≫ τ).ker)
    (w937731 : w059955 q ([] : List A'.IdealSheafData)) :
    w716446 k Y p :=
  w451611 A' q (G.emb ≫ τ) w441061 (w591527 G q τ hτ) w937731

@[simp]
theorem w219007 (G : w716446 k Y p) (A' : Scheme.{u})
    [AlgebraicGeometry.IsAffine A'] (q : A' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] [AlgebraicGeometry.LocallyOfFiniteType q]
    [AlgebraicGeometry.QuasiCompact q] (τ : G.w210473 ⟶ A')
    [AlgebraicGeometry.IsClosedImmersion τ] (hτ : τ ≫ q = G.w398194)
    (w441061 : w378854 (G.emb ≫ τ).ker)
    (w937731 : w059955 q ([] : List A'.IdealSheafData)) :
    (G.v643155 A' q τ hτ w441061 w937731).w210473 = A' := rfl

@[simp]
theorem w186103 (G : w716446 k Y p) (A' : Scheme.{u})
    [AlgebraicGeometry.IsAffine A'] (q : A' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] [AlgebraicGeometry.LocallyOfFiniteType q]
    [AlgebraicGeometry.QuasiCompact q] (τ : G.w210473 ⟶ A')
    [AlgebraicGeometry.IsClosedImmersion τ] (hτ : τ ≫ q = G.w398194)
    (w441061 : w378854 (G.emb ≫ τ).ker)
    (w937731 : w059955 q ([] : List A'.IdealSheafData)) :
    (G.v643155 A' q τ hτ w441061 w937731).w398194 = q := rfl

@[simp]
theorem w372649 (G : w716446 k Y p) (A' : Scheme.{u})
    [AlgebraicGeometry.IsAffine A'] (q : A' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] [AlgebraicGeometry.LocallyOfFiniteType q]
    [AlgebraicGeometry.QuasiCompact q] (τ : G.w210473 ⟶ A')
    [AlgebraicGeometry.IsClosedImmersion τ] (hτ : τ ≫ q = G.w398194)
    (w441061 : w378854 (G.emb ≫ τ).ker)
    (w937731 : w059955 q ([] : List A'.IdealSheafData)) :
    (G.v643155 A' q τ hτ w441061 w937731).emb = G.emb ≫ τ := rfl

private theorem w819654 {w459300 A A' : Scheme.{u}} (e : w459300 ⟶ A)
    [AlgebraicGeometry.IsClosedImmersion e] (σ : A ⟶ A') :
    w896909 σ (Scheme.Hom.ker e) = Scheme.Hom.ker (e ≫ σ) :=
  (Scheme.Hom.ker_comp e σ).symm

theorem w554328 [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : w716446 k Y p) (w851393 : w940945.{u}) (hAlg : w969571 w851393)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.w210473 ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.w398194)
    (w441061 : w378854 (G.emb ≫ τ).ker)
    (w937731 : w059955 q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : w626325 q τ c) :
    w974216 τ (G.w386473 w851393).w481659
      ((G.v643155 A' q τ hτ w441061 w937731).w386473 w851393).w481659 := by
  have w102701 : w896909 τ (Scheme.Hom.ker G.emb) = Scheme.Hom.ker (G.emb ≫ τ) :=
    w819654 G.emb τ
  have w513829 : w378854 (w896909 τ (Scheme.Hom.ker G.emb)) := by
    rw [w102701]; exact w441061
  have key : ∀ (J : A'.IdealSheafData) (hJ' : w378854 J),
      J = Scheme.Hom.ker (G.emb ≫ τ) →
      w974216 τ (G.w386473 w851393).w481659
        (w851393 k A' q J hJ' ([] : List A'.IdealSheafData) w937731).tow129261 →
      w974216 τ (G.w386473 w851393).w481659
        ((G.v643155 A' q τ hτ w441061 w937731).w386473 w851393).w481659 := by
    rintro J hJ' rfl h
    exact h
  exact key _ w513829 w102701
    (hAlg.pushforward k G.w210473 A' G.w398194 q τ hτ c hc hcodim
      (Scheme.Hom.ker G.emb) G.w607529 w513829 G.w113245 w937731)

theorem w950375 [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (G : w716446 k Y p) (w851393 : w940945.{u}) (hAlg : w969571 w851393)
    (hw : w676762 w851393)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.w210473 ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.w398194)
    (w441061 : w378854 (G.emb ≫ τ).ker)
    (w937731 : w059955 q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : w626325 q τ c) :
    (w315263 w851393 hw k Y p G).v472058
      (w315263 w851393 hw k Y p (G.v643155 A' q τ hτ w441061 w937731)) := by
  have P : w405433 (G.w386473 w851393)
      ((G.v643155 A' q τ hτ w441061 w937731).w386473 w851393) :=
    @w405433.w452070 k _ _ Y _ p _ (G.w386473 w851393)
      ((G.v643155 A' q τ hτ w441061 w937731).w386473 w851393) τ
      (inferInstanceAs (AlgebraicGeometry.IsClosedImmersion τ)) rfl
      (w554328 G w851393 hAlg A' q τ hτ w441061 w937731 c hc hcodim)
  exact P.w204880 (hw k Y p G) (hw k Y p (G.v643155 A' q τ hτ w441061 w937731))

private theorem w501826 [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : w716446 k Y p) (w851393 : w940945.{u})
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.w210473 ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.w398194)
    (w441061 : w378854 (G.emb ≫ τ).ker)
    (w937731 : w059955 q ([] : List A'.IdealSheafData)) :
    (G.w386473 w851393).emb ≫
        (show (G.w386473 w851393).w210473 ⟶
            ((G.v643155 A' q τ hτ w441061 w937731).w386473 w851393).w210473 from τ) =
      ((G.v643155 A' q τ hτ w441061 w937731).w386473 w851393).emb := rfl

private theorem w817325 [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : w716446 k Y p) (w851393 : w940945.{u})
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.w210473 ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.w398194)
    (w441061 : w378854 (G.emb ≫ τ).ker)
    (w937731 : w059955 q ([] : List A'.IdealSheafData)) :
    AlgebraicGeometry.IsClosedImmersion
      (show (G.w386473 w851393).w210473 ⟶
          ((G.v643155 A' q τ hτ w441061 w937731).w386473 w851393).w210473 from τ) :=
  inferInstanceAs (AlgebraicGeometry.IsClosedImmersion τ)

def w156147 [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : w716446 k Y p) (w851393 : w940945.{u}) (hAlg : w969571 w851393)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.w210473 ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.w398194)
    (w441061 : w378854 (G.emb ≫ τ).ker)
    (w937731 : w059955 q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : w626325 q τ c) :
    w405433 (G.w386473 w851393)
      ((G.v643155 A' q τ hτ w441061 w937731).w386473 w851393) :=
  @w405433.w452070 k _ _ Y _ p _ (G.w386473 w851393)
    ((G.v643155 A' q τ hτ w441061 w937731).w386473 w851393) τ
    (w817325 G w851393 A' q τ hτ w441061 w937731)
    (w501826 G w851393 A' q τ hτ w441061 w937731)
    (w554328 G w851393 hAlg A' q τ hτ w441061 w937731 c hc hcodim)

theorem w033798 [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : w716446 k Y p) (w851393 : w940945.{u}) (hAlg : w969571 w851393)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.w210473 ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.w398194)
    (w441061 : w378854 (G.emb ≫ τ).ker)
    (w937731 : w059955 q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : w626325 q τ c) :
    (G.w156147 w851393 hAlg A' q τ hτ w441061 w937731 c hc hcodim).w664440 =
      (show (G.w386473 w851393).w210473 ⟶
          ((G.v643155 A' q τ hτ w441061 w937731).w386473 w851393).w210473 from τ) :=
  @w405433.w553597 k _ _ Y _ p _ (G.w386473 w851393)
    ((G.v643155 A' q τ hτ w441061 w937731).w386473 w851393) τ
    (w817325 G w851393 A' q τ hτ w441061 w937731)
    (w501826 G w851393 A' q τ hτ w441061 w937731)
    (w554328 G w851393 hAlg A' q τ hτ w441061 w937731 c hc hcodim)

end w716446

end w947660

end
