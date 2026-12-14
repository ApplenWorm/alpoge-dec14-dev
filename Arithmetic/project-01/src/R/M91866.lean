import Mathlib
import R.M25534
import R.M29553
import R.M21731
import R.M12810
import R.M27196
import R.M10459
import R.M91027
import R.M44920
import R.M49707
import R.M87560
import R.M25903
import R.M01475
import R.M19847
import R.M99152
import R.M37177
import R.M20159
import R.M31313
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w315883

abbrev w625821 (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] (D : w716446 k Y w864074) (A : w940945.{u}) :
    w165114 D.w398194 (AlgebraicGeometry.Scheme.Hom.ker D.emb) [] :=
  A k D.w210473 D.w398194 (AlgebraicGeometry.Scheme.Hom.ker D.emb)
    D.w607529 [] D.w113245

theorem w164208 (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] (D : w716446 k Y w864074) (A : w940945.{u}) :
    (D.w386473 A).w481659 = (w625821 k Y w864074 D A).tow129261 :=
  D.w986024 A

structure w545558 (V : w432399.{u}) (A : w940945.{u}) : Prop where
  w416817 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
      [AlgebraicGeometry.QuasiCompact w864074] (D : w716446 k Y w864074) (i : ℕ),
      i ≤ (D.w386473 A).v725453 →
        TopologicalSpace.NoetherianSpace ↥((D.w386473 A).w917469 i)
  w654728 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
      [AlgebraicGeometry.QuasiCompact w864074] (D : w716446 k Y w864074) (i : ℕ),
      i ≤ (D.w386473 A).v725453 →
        Topology.IsClosedEmbedding ⇑((D.w386473 A).w440371 i).base
  w257514 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
      [AlgebraicGeometry.QuasiCompact w864074] (D : w716446 k Y w864074) (i : ℕ),
      i ≤ (D.w386473 A).v725453 →
      ∀ C ∈ irreducibleComponents ↥((D.w386473 A).w917469 i),
      ∀ ξ : ↥((D.w386473 A).w917469 i), IsGenericPoint ξ C →
      ∀ E ∈ (w625821 k Y w864074 D A).boundary i,
        ((D.w386473 A).w440371 i).base ξ ∉
          (E.support : Set ↥((w625821 k Y w864074 D A).v482225 i))
  w919757 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
      [AlgebraicGeometry.QuasiCompact w864074] (D : w716446 k Y w864074) (i : ℕ),
      i ≤ (D.w386473 A).v725453 →
      ∀ C ∈ irreducibleComponents ↥((D.w386473 A).w917469 i),
      ∀ ξ : ↥((D.w386473 A).w917469 i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑((D.w386473 A).w440371 i).base '' C),
        w529250 ((w625821 k Y w864074 D A).ideal i)
            (V ((D.w386473 A).v538031 i)
              ⟨⇑((D.w386473 A).w440371 i).base '' C, hC⟩)
            (((D.w386473 A).w440371 i).base ξ) ∧
          w900427 ((w625821 k Y w864074 D A).ideal i)
            (((D.w386473 A).w440371 i).base ξ) = 1

theorem w344589
    {V : w432399.{u}} (hV : w391966 V)
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
    (S : w534533 k Y w864074) (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.w917469 i)]
    (I : (S.v538031 i).IdealSheafData) (Mem : Set ↥(S.v538031 i))
    (w005232 : Topology.IsClosedEmbedding ⇑(S.w440371 i).base)
    (hmem : ∀ C ∈ irreducibleComponents ↥(S.w917469 i),
      ∀ ξ : ↥(S.w917469 i), IsGenericPoint ξ C → ((S.w440371 i).base ξ) ∉ Mem)
    (w763468 : ∀ C ∈ irreducibleComponents ↥(S.w917469 i),
      ∀ ξ : ↥(S.w917469 i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑(S.w440371 i).base '' C),
        w529250 I (V (S.v538031 i) ⟨⇑(S.w440371 i).base '' C, hC⟩) ((S.w440371 i).base ξ) ∧
          w900427 I ((S.w440371 i).base ξ) = 1)
    (w632393 : ∃ q : S.v538031 i ⟶ Spec (CommRingCat.of k),
      w515323 (S.v538031 i) q I 1 Mem (S.w558126 i))
    {C₁ C₂ : Set ↥(S.w917469 i)}
    (h₁ : C₁ ∈ S.w480388 i)
    (h₂ : C₂ ∈ irreducibleComponents ↥(S.w917469 i))
    (h₂' : C₂ ∉ S.w480388 i) :
    Disjoint C₁ C₂ := by
  obtain ⟨q, hq⟩ := w632393
  have hiso := w791839 (V := V) hV hq
  have w374427 := ((S.w920117 i C₁).1 h₁).1
  have w300674 := ((S.w920117 i C₁).1 h₁).2
  have w046261 : IsClosed C₁ := isClosed_of_mem_irreducibleComponents _ w374427
  have w098677 : IsClosed C₂ := isClosed_of_mem_irreducibleComponents _ h₂
  obtain ⟨ξ₁, w665027⟩ := QuasiSober.sober w374427.1 w046261
  obtain ⟨ξ₂, w865909⟩ := QuasiSober.sober h₂.1 w098677
  have w456290 : IsClosed (⇑(S.w440371 i).base '' C₁) := w005232.isClosedMap _ w046261
  have w217808 : IsClosed (⇑(S.w440371 i).base '' C₂) := w005232.isClosedMap _ w098677
  have w875608 : IsIrreducible (⇑(S.w440371 i).base '' C₁) :=
    w374427.1.image _ w005232.continuous.continuousOn
  have w475199 : IsIrreducible (⇑(S.w440371 i).base '' C₂) :=
    h₂.1.image _ w005232.continuous.continuousOn
  have hg1 : IsGenericPoint ((S.w440371 i).base ξ₁) (⇑(S.w440371 i).base '' C₁) :=
    w215152 w005232 w665027
  have hg2 : IsGenericPoint ((S.w440371 i).base ξ₂) (⇑(S.w440371 i).base '' C₂) :=
    w215152 w005232 w865909
  obtain ⟨w066561, w065186⟩ := w763468 C₁ w374427 ξ₁ w665027 w456290
  obtain ⟨w454730, w367925⟩ := w763468 C₂ h₂ ξ₂ w865909 w217808
  have w724744 :
      ((S.w440371 i).base ξ₂) ∉ ((S.w558126 i).support : Set ↥(S.v538031 i)) := by
    intro w145499
    apply h₂'
    rw [S.w920117 i C₂]
    exact ⟨h₂, (hg2.mem_closed_set_iff
      (hV.isClosed_support (S.v538031 i) (S.w558126 i))).mp w145499⟩
  rw [Set.disjoint_left]
  intro x hx1 hx2
  exact hiso
    ⟨⇑(S.w440371 i).base '' C₁, ⇑(S.w440371 i).base '' C₂,
      (S.w440371 i).base ξ₁, (S.w440371 i).base ξ₂, (S.w440371 i).base x,
      w456290, w217808, w875608, w475199, hg1, hg2, ⟨x, hx1, rfl⟩, ⟨x, hx2, rfl⟩⟩
    rfl w300674 w724744 (hmem C₁ w374427 ξ₁ w665027) (hmem C₂ h₂ ξ₂ w865909) w066561 w065186
    ((w723165 I ((S.w440371 i).base ξ₂)).1 (le_of_eq w367925.symm))

theorem w883168
    {V : w432399.{u}} (hV : w391966 V)
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
    (S : w534533 k Y w864074) (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.w917469 i)]
    (I : (S.v538031 i).IdealSheafData) (Mem : Set ↥(S.v538031 i))
    (w005232 : Topology.IsClosedEmbedding ⇑(S.w440371 i).base)
    (hmem : ∀ C ∈ irreducibleComponents ↥(S.w917469 i),
      ∀ ξ : ↥(S.w917469 i), IsGenericPoint ξ C → ((S.w440371 i).base ξ) ∉ Mem)
    (w763468 : ∀ C ∈ irreducibleComponents ↥(S.w917469 i),
      ∀ ξ : ↥(S.w917469 i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑(S.w440371 i).base '' C),
        w529250 I (V (S.v538031 i) ⟨⇑(S.w440371 i).base '' C, hC⟩) ((S.w440371 i).base ξ) ∧
          w900427 I ((S.w440371 i).base ξ) = 1)
    (w632393 : ∃ q : S.v538031 i ⟶ Spec (CommRingCat.of k),
      w515323 (S.v538031 i) q I 1 Mem (S.w558126 i)) :
    IsOpen (S.w584232 i) := by
  rw [w534533.w938959]
  exact w720964 _
    (fun C₁ hC₁ C₂ hC₂ w560215 =>
      w344589 hV S i I Mem w005232 hmem w763468 w632393 hC₁ hC₂ w560215)

theorem w051003
    {V : w432399.{u}} (hV : w391966 V)
    (hres : w818840.{u}) (hB : (w605563 hres).w089194)
    (w062432 : w603051.{u})
    (hind : w545558 V (w567758 hres w062432))
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] (D : w716446 k Y w864074) (i : ℕ)
    (hi : i < (D.w386473 (w567758 hres w062432)).v725453)
    {C₁ C₂ : Set ↥((D.w386473 (w567758 hres w062432)).w917469 i)}
    (h₁ : C₁ ∈ (D.w386473 (w567758 hres w062432)).w480388 i)
    (h₂ : C₂ ∈ irreducibleComponents
      ↥((D.w386473 (w567758 hres w062432)).w917469 i))
    (h₂' : C₂ ∉ (D.w386473 (w567758 hres w062432)).w480388 i) :
    Disjoint C₁ C₂ := by
  have := hind.w416817 k Y w864074 D i (le_of_lt hi)
  have hspec := (w696434.w254489 (w605563 hres) hB
      (w217395 D.w210473)).cert
      (w899520 k D.w210473 D.w398194 (AlgebraicGeometry.Scheme.Hom.ker D.emb) [])
      (w490135 k D.w210473 D.w398194
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) D.w607529 [] D.w113245)
      (le_of_eq (w345824 k D.w210473 D.w398194
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) []))
      i hi
  refine w344589 hV
    (D.w386473 (w567758 hres w062432)) i
    ((w625821 k Y w864074 D (w567758 hres w062432)).ideal i)
    (⋃ E ∈ (w625821 k Y w864074 D (w567758 hres w062432)).boundary i,
      (E.support : Set ↥((w625821 k Y w864074 D (w567758 hres w062432)).v482225 i)))
    (hind.w654728 k Y w864074 D i (le_of_lt hi)) ?_ ?_ ⟨_, hspec⟩ h₁ h₂ h₂'
  · intro C hC ξ hξ hx
    obtain ⟨E, hE, hxE⟩ := Set.mem_iUnion₂.mp hx
    exact hind.w257514 k Y w864074 D i (le_of_lt hi) C hC ξ hξ E hE hxE
  · exact hind.w919757 k Y w864074 D i (le_of_lt hi)

theorem w713505
    {V : w432399.{u}} (hV : w391966 V)
    (hres : w818840.{u}) (hB : (w605563 hres).w089194)
    (w062432 : w603051.{u})
    (hind : w545558 V (w567758 hres w062432))
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] (D : w716446 k Y w864074) :
    w534533.w920670 (D.w386473 (w567758 hres w062432)) := by
  intro i hi
  have := hind.w416817 k Y w864074 D i (le_of_lt hi)
  rw [w534533.w938959]
  exact w720964 _
    (fun C₁ hC₁ C₂ hC₂ w560215 =>
      w051003 hV hres hB w062432 hind k Y w864074 D i hi hC₁ hC₂ w560215)

theorem w615977
    {V : w432399.{u}} (hV : w391966 V)
    (hres : w818840.{u}) (hB : (w605563 hres).w089194)
    (w062432 : w603051.{u})
    (hind : w545558 V (w567758 hres w062432)) :
    w161826 (w567758 hres w062432) := by
  intro k _ _ Y w864074 _ _ _ _ D
  exact w713505 hV hres hB w062432 hind k Y w864074 D

end w315883

end w947660

end
