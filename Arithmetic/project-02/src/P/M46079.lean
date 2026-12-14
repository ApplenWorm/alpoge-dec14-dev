module
public import P.M62110
public import P.M62924
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

@[expose] public section

noncomputable section
namespace w439130.v875870
open AlgebraicGeometry CategoryTheory Limits IsLocalRing w667230

namespace w207360

variable {k : Type} [Field k] {V : w667230 k}

private lemma w088507 (V : w667230 k) : V.X.IsSeparated :=
  ⟨by rw [← terminal.comp_from V.toBase]; infer_instance⟩

private def w291562 (O : ValuationSubring V.K) (x : V.X)
    (h : w685947 O (algebraMap (V.X.presheaf.stalk x) V.K)) : V.X.presheaf.stalk x →+* O :=
  (algebraMap (V.X.presheaf.stalk x) V.K).codRestrict O h.1

private lemma w405562 (O : ValuationSubring V.K) (x : V.X)
    (h : w685947 O (algebraMap (V.X.presheaf.stalk x) V.K)) :
    IsLocalHom (w291562 O x h) := by
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  have hm : a ∈ maximalIdeal (V.X.presheaf.stalk x) := (mem_maximalIdeal a).2 hna
  have h1 := h.2 a hm
  have h2 := (O.valuation_eq_one_iff (w291562 O x h a)).1 ha
  exact (ne_of_lt h1) h2

private def w134995 (O : ValuationSubring V.K) (x : V.X)
    (h : w685947 O (algebraMap (V.X.presheaf.stalk x) V.K)) : Spec (CommRingCat.of O) ⟶ V.X :=
  Spec.map (CommRingCat.ofHom (w291562 O x h)) ≫ V.X.fromSpecStalk x

private lemma w010340 (O : ValuationSubring V.K) (x : V.X)
    (h : w685947 O (algebraMap (V.X.presheaf.stalk x) V.K)) :
    w134995 O x h (closedPoint (CommRingCat.of O)) = x := by
  have := w405562 O x h
  exact (congrArg (V.X.fromSpecStalk x)
    (Spec_closedPoint (f := CommRingCat.ofHom (w291562 O x h)))).trans
      Scheme.fromSpecStalk_closedPoint

private lemma w977820 (O : ValuationSubring V.K) (x : V.X)
    (h : w685947 O (algebraMap (V.X.presheaf.stalk x) V.K)) :
    Spec.map (CommRingCat.ofHom (algebraMap O V.K)) ≫ w134995 O x h =
      V.X.fromSpecStalk (genericPoint V.X) := by
  rw [w134995, ← Category.assoc, ← Spec.map_comp]
  exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec V.X).specializes trivial)

end w207360

open w207360 in
theorem w214354 : w207360 := by
  intro k _ V O x y hx hy
  have := w088507 V
  let S : ValuativeCommSq (terminal.from V.X) :=
    { R := O, K := V.K, i₁ := V.X.fromSpecStalk (genericPoint V.X), i₂ := terminal.from _,
      commSq := ⟨terminal.hom_ext _ _⟩ }
  have hS : Subsingleton S.commSq.LiftStruct := IsSeparated.valuativeCriterion _ S
  let l₁ : S.commSq.LiftStruct :=
    { l := w134995 O x hx, fac_left := w977820 O x hx,
      fac_right := terminal.hom_ext _ _ }
  let l₂ : S.commSq.LiftStruct :=
    { l := w134995 O y hy, fac_left := w977820 O y hy,
      fac_right := terminal.hom_ext _ _ }
  have hl : w134995 O x hx = w134995 O y hy :=
    congrArg (·.l) (Subsingleton.elim l₁ l₂)
  rw [← w010340 O x hx, ← w010340 O y hy, hl]

end w439130.v875870
