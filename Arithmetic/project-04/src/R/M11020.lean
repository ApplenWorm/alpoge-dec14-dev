import Mathlib
import R.M41749
import R.M97060
import R.M29553
import R.M86067
import R.M92401
import R.M27196
import R.M08114
import R.M54429
import R.M47841
import R.M67285
import R.M44920

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

namespace w315883

theorem w394160 : w187587.{u} := by
  intro W T U T' hT'
  simp only [w198017]
  exact w498932 U.ι T T' hT'

theorem w266432 : w391966 (w889010.{u}) :=
  w963316 w532624 w897450 w394160

private theorem w908907 :
    ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)), Smooth p →
      ∀ T : Closeds ↥W, IsIrreducible (T : Set ↥W) →
      Smooth ((w889010 W T).subschemeι ≫ p) →
      (∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ (T : Set ↥W)) →
      ∀ x ∈ (T : Set ↥W), w947660.w900427 (w889010 W T) x = 1 := by
  intro k _ _ W p hp T hirr w387345 hcomp x hx
  rw [w198017] at w387345 ⊢
  exact w398750 p hp T hirr w387345 hcomp x hx

private theorem w721450 :
    ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens), Smooth p → Smooth (U.ι ≫ p) := by
  intro k _ _ W p U hp
  have : Smooth p := hp
  infer_instance

private theorem w108501 :
    ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (H : (U.toScheme).IdealSheafData),
      w208929 (U.ι ≫ p) H →
      ∀ (T : Closeds ↥W) (S : Closeds ↥(H.subscheme)),
        (S : Set ↥(H.subscheme)) = (H.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W) →
        (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme)) →
        Smooth ((w889010 W T).subschemeι ≫ p) →
        Smooth ((w889010 H.subscheme S).subschemeι ≫ (H.subschemeι ≫ (U.ι ≫ p))) := by
  intro k _ _ W p U H hH T S hS w569163 hT
  rw [w198017] at hT ⊢
  exact w639969 p U H hH T S hS w569163 hT

private theorem w893212 :
    ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (T : Closeds ↥W)
      (S : Closeds ↥(U.toScheme)),
      (S : Set ↥(U.toScheme)) = U.ι.base ⁻¹' (T : Set ↥W) →
      Smooth ((w889010 W T).subschemeι ≫ p) →
      Smooth ((w889010 U.toScheme S).subschemeι ≫ (U.ι ≫ p)) := by
  intro k _ _ W p U T S hS hT
  rw [w198017] at hT ⊢
  exact w276277 (U.ι ≫ p)
    (w498932 U.ι T S hS).symm
    (w619013 U.ι
      (Scheme.IdealSheafData.vanishingIdeal T) p hT)

theorem w954235 : w114367 (w889010.{u}) where
  w536769 := w908907
  w095326 := w721450
  w124747 := w108501
  w916818 := w893212

theorem w293915 {k : Type u} [Field k] [CharZero k]
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : w515323 W p I m Mem Z) :
    w458848 (w889010.{u}) W p I m Mem Z :=
  w372894 w266432 w954235 h

end w315883

theorem w468520 (k : Type u) [Field k] : w403593.{u} k := by
  refine ⟨?_, ?_, ?_⟩
  · intro V W f hf J w513829
    have : IsOpenImmersion f := hf
    exact w378854.w664295 w513829 f
  · intro V W f hf D
    have : IsOpenImmersion f := hf
    exact w315883.w671123 f D (w076794 f D) (w202893 f D)
  · intro V W f hf p D hD
    have : IsOpenImmersion f := hf
    exact w315883.w317179 f p D hD

theorem w515323.w548770 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : w515323 W p I m Mem Z) {V : Scheme.{u}} (f : V ⟶ W)
    [IsOpenImmersion f] :
    w515323 V (f ≫ p) (I.comap f) m (f.base ⁻¹' Mem) (Z.comap f) :=
  h.w664295 (w468520 k) f

end w947660

end
