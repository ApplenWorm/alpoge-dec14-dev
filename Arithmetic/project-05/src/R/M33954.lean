import Mathlib
import R.M94334
import R.M66304
import R.M53536
import R.M28711
import R.M00076
import R.M68617
import R.M86160
import R.M97060
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : w624375 p U m} {S : Finset (Fin m)} {s : Fin m}

theorem w409827 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (w512847 : w360251 Z U = c.w230504 S) (i : Fin m) (hi : i ∈ S) :
    c.v724479 i ∈ Z.ideal ⟨U, hU⟩ := by
  rw [w624375.w301477 c hU Z S w512847]
  exact Ideal.subset_span (Set.mem_image_of_mem c.v724479 (Finset.mem_coe.mpr hi))

theorem w126876 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (w512847 : w360251 Z U = c.w230504 S) (i : Fin m) (hi : i ∈ S) :
    (Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (c.v724479 i) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact w409827 hU Z w512847 i hi

theorem w908017 (hU : IsAffineOpen U) (B : w248731 π c S s)
    (hB : IsPullback B.w667821.map (π.resLE U B.domain B.w806573) (w679471 k m S s) c.map) :
    IsAffineOpen B.domain := by
  have w581553 : IsAffine U.toScheme := hU
  have hA : IsAffine (w517865 k m) := inferInstance
  have hP : IsAffine (Limits.pullback (w679471 k m S s) c.map) := inferInstance
  exact IsAffine.of_isIso hB.isoPullback.hom

private theorem w536434 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (w512847 : w360251 Z U = c.w230504 S) (B : w248731 π c S s) :
    ∀ a ∈ Z.ideal ⟨U, hU⟩,
      ((Ideal.Quotient.mk (Ideal.span {B.w667821.v724479 s})).comp
          (π.appLE U B.domain B.w806573).hom) a = 0 := by
  have key : Ideal.span (c.v724479 '' (S : Set (Fin m))) ≤
      Ideal.comap (π.appLE U B.domain B.w806573).hom
        (Ideal.span {B.w667821.v724479 s}) := by
    rw [Ideal.span_le]
    rintro x ⟨i, hi, rfl⟩
    have hmem : (π.appLE U B.domain B.w806573).hom (c.v724479 i) ∈
        Ideal.span {B.w667821.v724479 s} := by
      by_cases his : i = s
      · subst his
        rw [w248731.w724764 B]
        exact Ideal.mem_span_singleton_self _
      · rw [w248731.w198486 B i (Finset.mem_coe.mp hi) his]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    exact hmem
  intro a ha
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
  rw [w624375.w301477 c hU Z S w512847] at ha
  exact Ideal.mem_comap.mp (key ha)

def w159564 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (w512847 : w360251 Z U = c.w230504 S) (B : w248731 π c S s) (_hs : s ∈ S) :
    (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) →+* (Γ(X₁, B.domain) ⧸ Ideal.span {B.w667821.v724479 s}) :=
  Ideal.Quotient.lift (Z.ideal ⟨U, hU⟩)
    ((Ideal.Quotient.mk (Ideal.span {B.w667821.v724479 s})).comp
      (π.appLE U B.domain B.w806573).hom)
    (w536434 hU Z w512847 B)

theorem w660047 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (w512847 : w360251 Z U = c.w230504 S) (B : w248731 π c S s) (hs : s ∈ S)
    (a : Γ(X, U)) :
    w159564 hU Z w512847 B hs ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) =
      (Ideal.Quotient.mk (Ideal.span {B.w667821.v724479 s}))
        ((π.appLE U B.domain B.w806573).hom a) :=
  rfl

def w546173 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (w512847 : w360251 Z U = c.w230504 S) (B : w248731 π c S s) (hs : s ∈ S) :
    MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) →+*
      (Γ(X₁, B.domain) ⧸ Ideal.span {B.w667821.v724479 s}) :=
  MvPolynomial.eval₂Hom (w159564 hU Z w512847 B hs)
    (fun t => (Ideal.Quotient.mk (Ideal.span {B.w667821.v724479 s})) (B.w667821.v724479 t.1))

theorem w912428 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (w512847 : w360251 Z U = c.w230504 S) (B : w248731 π c S s) (hs : s ∈ S)
    (r : Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :
    w546173 hU Z w512847 B hs (MvPolynomial.C r) = w159564 hU Z w512847 B hs r :=
  MvPolynomial.eval₂Hom_C _ _ r

theorem w061904 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (w512847 : w360251 Z U = c.w230504 S) (B : w248731 π c S s) (hs : s ∈ S)
    (t : ↥(S.erase s)) :
    w546173 hU Z w512847 B hs (MvPolynomial.X t) =
      (Ideal.Quotient.mk (Ideal.span {B.w667821.v724479 s})) (B.w667821.v724479 t.1) :=
  MvPolynomial.eval₂Hom_X' _ _ t

private def w327838 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : w624375 p U m) (w744042 : Finset (Fin m)) (w833695 : Fin m) (j : Fin m) :
    MvPolynomial ↥(w744042.erase w833695) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  if h : j ∈ w744042.erase w833695 then MvPolynomial.X ⟨j, h⟩
  else MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (cc.v724479 j))

private theorem w939874 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : w624375 p U m) (w744042 : Finset (Fin m)) (w833695 : Fin m) (j : Fin m)
    (h : j ∈ w744042.erase w833695) :
    w327838 hU Z cc w744042 w833695 j = MvPolynomial.X ⟨j, h⟩ :=
  dif_pos h

private theorem w101581 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : w624375 p U m) (w744042 : Finset (Fin m)) (w833695 : Fin m) (j : Fin m)
    (h : j ∉ w744042.erase w833695) :
    w327838 hU Z cc w744042 w833695 j =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (cc.v724479 j)) :=
  dif_neg h

private def w808819 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : w624375 p U m) (w744042 : Finset (Fin m)) (w833695 : Fin m) :
    MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) →+*
      MvPolynomial ↥(w744042.erase w833695) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  MvPolynomial.eval₂Hom
    ((MvPolynomial.C : (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) →+*
        MvPolynomial ↥(w744042.erase w833695) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩)).comp
      (Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)))
    (fun i => w327838 hU Z cc w744042 w833695 i.down)

private theorem w586987 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : w624375 p U m) (w744042 : Finset (Fin m)) (w833695 : Fin m) (a : Γ(X, U)) :
    w808819 hU Z cc w744042 w833695 (MvPolynomial.C a) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) :=
  MvPolynomial.eval₂Hom_C _ _ a

private theorem w462487 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : w624375 p U m) (w744042 : Finset (Fin m)) (w833695 : Fin m) (j : Fin m) :
    w808819 hU Z cc w744042 w833695 (MvPolynomial.X (ULift.up j)) = w327838 hU Z cc w744042 w833695 j :=
  MvPolynomial.eval₂Hom_X' _ _ (ULift.up j)

private theorem w549165 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (w512847 : w360251 Z U = c.w230504 S) (B : w248731 π c S s) (hs : s ∈ S)
    (i : Fin m) :
    w808819 hU Z c S s (B.w936884 i) = 0 := by
  have hpr : B.w936884 i =
      (if i ∈ S ∧ i ≠ s then
          MvPolynomial.X (ULift.up i) * MvPolynomial.X (ULift.up s)
        else MvPolynomial.X (ULift.up i)) - MvPolynomial.C (c.v724479 i) := rfl
  have w030501 : s ∉ S.erase s := fun hc => (Finset.mem_erase.mp hc).1 rfl
  rw [hpr]
  by_cases h : i ∈ S ∧ i ≠ s
  · rw [if_pos h, map_sub, map_mul, w462487, w462487, w586987,
      w101581 hU Z c S s s w030501,
      w126876 hU Z w512847 s hs, w126876 hU Z w512847 i h.1, map_zero,
      mul_zero, sub_zero]
  · have hnot : i ∉ S.erase s := fun hc =>
      h ⟨(Finset.mem_erase.mp hc).2, (Finset.mem_erase.mp hc).1⟩
    rw [if_neg h, map_sub, w462487, w586987,
      w101581 hU Z c S s i hnot, sub_self]

private theorem w001779 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (w512847 : w360251 Z U = c.w230504 S) (B : w248731 π c S s) (hs : s ∈ S) :
    ∀ a ∈ Ideal.span (Set.range B.w936884), w808819 hU Z c S s a = 0 := by
  have hsub : Ideal.span (Set.range B.w936884) ≤ RingHom.ker (w808819 hU Z c S s) := by
    rw [Ideal.span_le]
    rintro x ⟨i, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker]
    exact w549165 hU Z w512847 B hs i
  intro a ha
  exact RingHom.mem_ker.mp (hsub ha)

private def w785227 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (w512847 : w360251 Z U = c.w230504 S) (B : w248731 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.w667821.map (π.resLE U B.domain B.w806573) (w679471 k m S s) c.map) :
    Γ(X₁, B.domain) →+* MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  (Ideal.Quotient.lift (Ideal.span (Set.range B.w936884)) (w808819 hU Z c S s)
      (w001779 hU Z w512847 B hs)).comp
    (RingEquiv.ofBijective B.w006844 (B.w525191 hU hB)).symm.toRingHom

private theorem w711551 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (w512847 : w360251 Z U = c.w230504 S) (B : w248731 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.w667821.map (π.resLE U B.domain B.w806573) (w679471 k m S s) c.map)
    (f : MvPolynomial (ULift.{u} (Fin m)) Γ(X, U)) :
    w785227 hU Z w512847 B hs hB (B.w026246 f) = w808819 hU Z c S s f := by
  have h1 : (RingEquiv.ofBijective B.w006844 (B.w525191 hU hB)).symm
      (B.w026246 f) = (Ideal.Quotient.mk (Ideal.span (Set.range B.w936884))) f := by
    apply (RingEquiv.ofBijective B.w006844 (B.w525191 hU hB)).injective
    rw [RingEquiv.apply_symm_apply]
    exact (w248731.w701206 B f).symm
  have h2 : w785227 hU Z w512847 B hs hB (B.w026246 f)
      = (Ideal.Quotient.lift (Ideal.span (Set.range B.w936884)) (w808819 hU Z c S s)
          (w001779 hU Z w512847 B hs))
          ((RingEquiv.ofBijective B.w006844 (B.w525191 hU hB)).symm
            (B.w026246 f)) := rfl
  simp only [h2, h1, Ideal.Quotient.lift_mk]

private theorem w118817 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (w512847 : w360251 Z U = c.w230504 S) (B : w248731 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.w667821.map (π.resLE U B.domain B.w806573) (w679471 k m S s) c.map)
    (i : Fin m) :
    w785227 hU Z w512847 B hs hB (B.w667821.v724479 i) = w327838 hU Z c S s i := by
  rw [← w248731.w817804 B i, w711551, w462487]

private theorem w708667 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (w512847 : w360251 Z U = c.w230504 S) (B : w248731 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.w667821.map (π.resLE U B.domain B.w806573) (w679471 k m S s) c.map) :
    w785227 hU Z w512847 B hs hB (B.w667821.v724479 s) = 0 := by
  rw [w118817 hU Z w512847 B hs hB s,
    w101581 hU Z c S s s (fun hc => (Finset.mem_erase.mp hc).1 rfl),
    w126876 hU Z w512847 s hs, map_zero]

private def w796422 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (w512847 : w360251 Z U = c.w230504 S) (B : w248731 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.w667821.map (π.resLE U B.domain B.w806573) (w679471 k m S s) c.map) :
    (Γ(X₁, B.domain) ⧸ Ideal.span {B.w667821.v724479 s}) →+*
      MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  Ideal.Quotient.lift (Ideal.span {B.w667821.v724479 s}) (w785227 hU Z w512847 B hs hB)
    (by
      intro a ha
      obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul, w708667 hU Z w512847 B hs hB, mul_zero])

private theorem w406062 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (w512847 : w360251 Z U = c.w230504 S) (B : w248731 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.w667821.map (π.resLE U B.domain B.w806573) (w679471 k m S s) c.map)
    (a : Γ(X₁, B.domain)) :
    w796422 hU Z w512847 B hs hB ((Ideal.Quotient.mk (Ideal.span {B.w667821.v724479 s})) a)
      = w785227 hU Z w512847 B hs hB a :=
  rfl

theorem w867196 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (w512847 : w360251 Z U = c.w230504 S) (B : w248731 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.w667821.map (π.resLE U B.domain B.w806573) (w679471 k m S s) c.map) :
    Function.Bijective (w546173 hU Z w512847 B hs) := by
  have hcomp : (w546173 hU Z w512847 B hs).comp (w808819 hU Z c S s)
      = (Ideal.Quotient.mk (Ideal.span {B.w667821.v724479 s})).comp B.w026246 := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro a
      simp only [RingHom.comp_apply]
      rw [w586987, w248731.w963233 B a, w912428, w660047]
    · rintro ⟨i⟩
      simp only [RingHom.comp_apply]
      rw [w462487, w248731.w817804 B i]
      by_cases h : i ∈ S.erase s
      · rw [w939874 hU Z c S s i h, w061904]
      · have w214820 : (π.appLE U B.domain B.w806573).hom (c.v724479 i) = B.w667821.v724479 i := by
          by_cases his : i = s
          · subst his
            exact w248731.w724764 B
          · exact w248731.w646036 B i
              (fun hi => h (Finset.mem_erase.mpr ⟨his, hi⟩))
        rw [w101581 hU Z c S s i h, w912428, w660047, w214820]
  constructor
  · have hleft : (w796422 hU Z w512847 B hs hB).comp (w546173 hU Z w512847 B hs)
        = RingHom.id (MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩)) := by
      refine MvPolynomial.ringHom_ext ?_ ?_
      · intro r
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [w912428, w660047, w406062, ← w248731.w963233 B a,
          w711551, w586987]
      · intro t
        simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [w061904, w406062, w118817]
        exact w939874 hU Z c S s t.1 t.2
    intro x y hxy
    have hx : w796422 hU Z w512847 B hs hB ((w546173 hU Z w512847 B hs) x) = x :=
      DFunLike.congr_fun hleft x
    have hy : w796422 hU Z w512847 B hs hB ((w546173 hU Z w512847 B hs) y) = y :=
      DFunLike.congr_fun hleft y
    rw [← hx, ← hy, hxy]
  · intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨f, rfl⟩ := B.w666849 hU hB b
    exact ⟨w808819 hU Z c S s f, DFunLike.congr_fun hcomp f⟩

def w416188 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (w512847 : w360251 Z U = c.w230504 S) (B : w248731 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.w667821.map (π.resLE U B.domain B.w806573) (w679471 k m S s) c.map) :
    (Γ(X₁, B.domain) ⧸ Ideal.span {B.w667821.v724479 s}) ≃+*
      MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  (RingEquiv.ofBijective (w546173 hU Z w512847 B hs) (w867196 hU Z w512847 B hs hB)).symm

theorem w134135 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (w512847 : w360251 Z U = c.w230504 S) (B : w248731 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.w667821.map (π.resLE U B.domain B.w806573) (w679471 k m S s) c.map)
    (f : MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩)) :
    (w416188 hU Z w512847 B hs hB).symm f = w546173 hU Z w512847 B hs f :=
  rfl

theorem w122817 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (w512847 : w360251 Z U = c.w230504 S) (B : w248731 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.w667821.map (π.resLE U B.domain B.w806573) (w679471 k m S s) c.map)
    (a : Γ(X, U)) :
    w416188 hU Z w512847 B hs hB
        ((Ideal.Quotient.mk (Ideal.span {B.w667821.v724479 s}))
          ((π.appLE U B.domain B.w806573).hom a)) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) := by
  apply (w416188 hU Z w512847 B hs hB).symm.injective
  rw [RingEquiv.symm_apply_apply, w134135, w912428, w660047]

theorem w557663 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (w512847 : w360251 Z U = c.w230504 S) (B : w248731 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.w667821.map (π.resLE U B.domain B.w806573) (w679471 k m S s) c.map)
    (i : Fin m) (hi : i ∈ S) (his : i ≠ s) :
    w416188 hU Z w512847 B hs hB
        ((Ideal.Quotient.mk (Ideal.span {B.w667821.v724479 s})) (B.w667821.v724479 i)) =
      MvPolynomial.X ⟨i, Finset.mem_erase.mpr ⟨his, hi⟩⟩ := by
  apply (w416188 hU Z w512847 B hs hB).symm.injective
  rw [RingEquiv.symm_apply_apply, w134135]
  exact (w061904 hU Z w512847 B hs ⟨i, Finset.mem_erase.mpr ⟨his, hi⟩⟩).symm

theorem w784739 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (w512847 : w360251 Z U = c.w230504 S) (B : w248731 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.w667821.map (π.resLE U B.domain B.w806573) (w679471 k m S s) c.map) :
    w416188 hU Z w512847 B hs hB
        ((Ideal.Quotient.mk (Ideal.span {B.w667821.v724479 s})) (B.w667821.v724479 s)) = 0 := by
  have h : (Ideal.Quotient.mk (Ideal.span {B.w667821.v724479 s})) (B.w667821.v724479 s) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  rw [h, map_zero]

theorem w940703 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (w512847 : w360251 Z U = c.w230504 S) (B : w248731 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.w667821.map (π.resLE U B.domain B.w806573) (w679471 k m S s) c.map)
    (i : Fin m) (hi : i ∉ S) :
    w416188 hU Z w512847 B hs hB
        ((Ideal.Quotient.mk (Ideal.span {B.w667821.v724479 s})) (B.w667821.v724479 i)) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (c.v724479 i)) := by
  have h : B.w667821.v724479 i = (π.appLE U B.domain B.w806573).hom (c.v724479 i) :=
    (w248731.w646036 B i hi).symm
  rw [h]
  exact w122817 hU Z w512847 B hs hB (c.v724479 i)

theorem w543043 (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : w718279 π Z) (w512847 : w360251 Z U = c.w230504 S) (hs : s ∈ S) :
    IsAffineOpen (w966279 π c S hπ w512847 s hs).domain :=
  w908017 hU (w966279 π c S hπ w512847 s hs)
    (w543789 π c S hπ w512847 s hs)

def w511594 (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : w718279 π Z) (w512847 : w360251 Z U = c.w230504 S) (hs : s ∈ S) :
    (Γ(X₁, (w966279 π c S hπ w512847 s hs).domain) ⧸
        Ideal.span {(w966279 π c S hπ w512847 s hs).w667821.v724479 s}) ≃+*
      MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  w416188 hU Z w512847 (w966279 π c S hπ w512847 s hs) hs
    (w543789 π c S hπ w512847 s hs)

theorem w617014 (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : w718279 π Z) (w512847 : w360251 Z U = c.w230504 S) (hs : s ∈ S)
    (a : Γ(X, U)) :
    w511594 hU hπ w512847 hs
        ((Ideal.Quotient.mk
            (Ideal.span {(w966279 π c S hπ w512847 s hs).w667821.v724479 s}))
          ((π.appLE U (w966279 π c S hπ w512847 s hs).domain
            (w966279 π c S hπ w512847 s hs).w806573).hom a)) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) :=
  w122817 hU Z w512847 (w966279 π c S hπ w512847 s hs) hs
    (w543789 π c S hπ w512847 s hs) a

theorem w127518 (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : w718279 π Z) (w512847 : w360251 Z U = c.w230504 S) (hs : s ∈ S)
    (i : Fin m) (hi : i ∈ S) (his : i ≠ s) :
    w511594 hU hπ w512847 hs
        ((Ideal.Quotient.mk
            (Ideal.span {(w966279 π c S hπ w512847 s hs).w667821.v724479 s}))
          ((w966279 π c S hπ w512847 s hs).w667821.v724479 i)) =
      MvPolynomial.X ⟨i, Finset.mem_erase.mpr ⟨his, hi⟩⟩ :=
  w557663 hU Z w512847 (w966279 π c S hπ w512847 s hs) hs
    (w543789 π c S hπ w512847 s hs) i hi his

theorem w284722 (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : w718279 π Z) (w512847 : w360251 Z U = c.w230504 S) (hs : s ∈ S) :
    w511594 hU hπ w512847 hs
        ((Ideal.Quotient.mk
            (Ideal.span {(w966279 π c S hπ w512847 s hs).w667821.v724479 s}))
          ((w966279 π c S hπ w512847 s hs).w667821.v724479 s)) = 0 :=
  w784739 hU Z w512847 (w966279 π c S hπ w512847 s hs) hs
    (w543789 π c S hπ w512847 s hs)

theorem w740464 (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : w718279 π Z) (w512847 : w360251 Z U = c.w230504 S) (hs : s ∈ S)
    (i : Fin m) (hi : i ∉ S) :
    w511594 hU hπ w512847 hs
        ((Ideal.Quotient.mk
            (Ideal.span {(w966279 π c S hπ w512847 s hs).w667821.v724479 s}))
          ((w966279 π c S hπ w512847 s hs).w667821.v724479 i)) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (c.v724479 i)) :=
  w940703 hU Z w512847 (w966279 π c S hπ w512847 s hs) hs
    (w543789 π c S hπ w512847 s hs) i hi

theorem w440079 (hU : IsAffineOpen U)
    {Z : X.IdealSheafData} (hπ : w718279 π Z)
    (w512847 : w360251 Z U = c.w230504 S) (hs : s ∈ S) :
    (w642662 π Z).ideal
        ⟨(w966279 π c S hπ w512847 s hs).domain,
          w543043 hU hπ w512847 hs⟩ =
      Ideal.span {(w966279 π c S hπ w512847 s hs).w667821.v724479 s} := by
  rw [w624375.w301477 (w966279 π c S hπ w512847 s hs).w667821
      (w543043 hU hπ w512847 hs) (w642662 π Z) {s}
      (w248731.w040769 (w966279 π c S hπ w512847 s hs) Z hs w512847),
    Finset.coe_singleton, Set.image_singleton]

end w947660

end
