import Mathlib
import R.M94334
import R.M61719
import R.M66304
import R.M80447
import R.M37177
import R.M20159
import R.M05136
import R.M31313

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

def w566376 {V : Scheme.{u}} {I J : V.IdealSheafData} (h : I = J) :
    I.subscheme ≅ J.subscheme :=
  eqToIso (congrArg (fun K : V.IdealSheafData => K.subscheme) h)

@[reassoc (attr := simp)]
theorem w962192 {V : Scheme.{u}} {I J : V.IdealSheafData} (h : I = J) :
    (w566376 h).hom ≫ J.subschemeι = I.subschemeι := by
  subst h
  simp [w566376]

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]

structure w405433 (S S' : w534533 k Y w864074) where
  w664440 : S.w210473 ⟶ S'.w210473
  w751721 : AlgebraicGeometry.IsClosedImmersion w664440
  w902292 : S.emb ≫ w664440 = S'.emb
  w765717 : S.v725453 = S'.v725453
  w679184 : ∀ i : ℕ, i ≤ S'.v725453 → (S.v538031 i ⟶ S'.v538031 i)
  w872369 :
    ∀ (i : ℕ) (hi : i ≤ S'.v725453), AlgebraicGeometry.IsClosedImmersion (w679184 i hi)
  w038456 :
    w679184 0 (Nat.zero_le _) ≫ S'.w481659.isoZero.hom =
      S.w481659.isoZero.hom ≫ w664440
  w768486 :
    ∀ (i : ℕ) (hi : i < S'.v725453),
      w679184 (i + 1) hi ≫ S'.w034668 i = S.w034668 i ≫ w679184 i hi.le
  w366638 :
    ∀ (i : ℕ) (hi : i < S'.v725453),
      S'.w558126 i = w896909 (w679184 i hi.le) (S.w558126 i)
  w234373 :
    ∀ (i : ℕ) (hi : i < S'.v725453),
      (w679184 (i + 1) hi).ker =
        w138317 (S'.w034668 i) (S'.w558126 i) (w679184 i hi.le).ker

namespace w405433

section Basic

variable {S S' : w534533 k Y w864074}

instance w573393 (P : w405433 S S') :
    AlgebraicGeometry.IsClosedImmersion P.w664440 :=
  P.w751721

instance w871563 (P : w405433 S S') (i : ℕ) (hi : i ≤ S'.v725453) :
    AlgebraicGeometry.IsClosedImmersion (P.w679184 i hi) :=
  P.w872369 i hi

theorem w103073 (P : w405433 S S') {i : ℕ} (hi : i ≤ S'.v725453) : i ≤ S.v725453 :=
  hi.trans_eq P.w765717.symm

end Basic

section w832263

variable (S S' : w534533 k Y w864074) (f : S.w210473 ⟶ S'.w210473)
  [AlgebraicGeometry.IsClosedImmersion f]

private theorem w971135
    (h : w974216 f S.w481659 S'.w481659) (i : ℕ) (hi : i ≤ S'.v725453) :
    AlgebraicGeometry.IsClosedImmersion (h.2.choose i (hi.trans_eq h.1.symm)) :=
  h.2.choose_spec.1 i (hi.trans_eq h.1.symm)

private theorem w182863
    (h : w974216 f S.w481659 S'.w481659) :
    h.2.choose 0 ((Nat.zero_le S'.v725453).trans_eq h.1.symm) ≫ S'.w481659.isoZero.hom =
      S.w481659.isoZero.hom ≫ f := by
  exact h.2.choose_spec.2.1

private theorem w377548
    (h : w974216 f S.w481659 S'.w481659) (i : ℕ) (hi : i < S'.v725453) :
    h.2.choose (i + 1) (hi.trans_eq h.1.symm) ≫ S'.w034668 i =
      S.w034668 i ≫ h.2.choose i (hi.le.trans_eq h.1.symm) :=
  h.2.choose_spec.2.2.1 i (hi.trans_eq h.1.symm)

private theorem w199812
    (h : w974216 f S.w481659 S'.w481659) (i : ℕ) (hi : i < S'.v725453) :
    S'.w558126 i =
      w896909 (h.2.choose i (hi.le.trans_eq h.1.symm)) (S.w558126 i) :=
  h.2.choose_spec.2.2.2.1 i (hi.trans_eq h.1.symm)

private theorem w799954
    (h : w974216 f S.w481659 S'.w481659) (i : ℕ) (hi : i < S'.v725453) :
    (h.2.choose (i + 1) (hi.trans_eq h.1.symm)).ker =
      w138317 (S'.w034668 i) (S'.w558126 i)
        (h.2.choose i (hi.le.trans_eq h.1.symm)).ker :=
  h.2.choose_spec.2.2.2.2 i (hi.trans_eq h.1.symm)

def w452070 (w246726 : S.emb ≫ f = S'.emb)
    (h : w974216 f S.w481659 S'.w481659) : w405433 S S' where
  w664440 := f
  w751721 := inferInstance
  w902292 := w246726
  w765717 := h.1
  w679184 := fun i hi => h.2.choose i (hi.trans_eq h.1.symm)
  w872369 := fun i hi => w971135 S S' f h i hi
  w038456 := w182863 S S' f h
  w768486 := fun i hi => w377548 S S' f h i hi
  w366638 := fun i hi => w199812 S S' f h i hi
  w234373 := fun i hi => w799954 S S' f h i hi

theorem w553597 (w246726 : S.emb ≫ f = S'.emb)
    (h : w974216 f S.w481659 S'.w481659) :
    (w452070 S S' f w246726 h).w664440 = f := rfl

end w832263

section w233207

variable {S S' : w534533 k Y w864074}

private theorem w381763 {T T' : w534533 k Y w864074}
    (P : w405433 T T') (i : ℕ) :
    ∀ hi : i ≤ T'.v725453, (T.w673570 i).map (P.w679184 i hi) = T'.w673570 i := by
  induction i with
  | zero =>
    intro hi
    have key : T.w481659.isoZero.inv ≫ P.w679184 0 hi
        = P.w664440 ≫ T'.w481659.isoZero.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← P.w038456, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    have hcomp : (T.emb ≫ T.w481659.isoZero.inv) ≫ P.w679184 0 hi
        = T'.emb ≫ T'.w481659.isoZero.inv := by
      rw [Category.assoc, key, ← Category.assoc, P.w902292]
    rw [w534533.w714133, w534533.w714133, ← Scheme.Hom.ker_comp, hcomp]
  | succ n ih =>
    intro hi
    have hn : n < T'.v725453 := Nat.lt_of_succ_le hi
    have : AlgebraicGeometry.IsNoetherian (T.v538031 (n + 1)) :=
      T.w842751 (n + 1) (P.w103073 hi)
    have : AlgebraicGeometry.IsNoetherian (T'.v538031 (n + 1)) :=
      T'.w842751 (n + 1) hi
    have hsq : P.w679184 (n + 1) hi ≫ T'.w034668 n = T.w034668 n ≫ P.w679184 n hn.le :=
      P.w768486 n hn
    have w221870 : (T.w558126 n).map (P.w679184 n hn.le) = T'.w558126 n := by
      rw [w348160, P.w366638 n hn, w630929]
    have w441061 : Scheme.Hom.ker (P.w679184 (n + 1) hi)
        = w138317 (T'.w034668 n) ((T.w558126 n).map (P.w679184 n hn.le))
            (Scheme.Hom.ker (P.w679184 n hn.le)) := by
      rw [w221870]
      exact P.w234373 n hn
    have w137697 := w862782 (P.w679184 n hn.le)
      (T.w558126 n) (T.w673570 n) (T.w034668 n) (T'.w034668 n)
      (P.w679184 (n + 1) hi) hsq w441061
    rw [w534533.w557306, w534533.w557306, w137697, ih hn.le, w221870]

theorem w235382 (P : w405433 S S') (i : ℕ) (hi : i ≤ S'.v725453) :
    ∃ e : S.w917469 i ≅ S'.w917469 i,
      e.hom ≫ S'.w440371 i = S.w440371 i ≫ P.w679184 i hi := by
  have w428092 := w381763 P i hi
  have hA : Scheme.Hom.ker (S.w440371 i) = S.w673570 i := by
    rw [S.w856273]
    exact Scheme.IdealSheafData.ker_subschemeι _
  have hA' : Scheme.Hom.ker (S'.w440371 i) = S'.w673570 i := by
    rw [S'.w856273]
    exact Scheme.IdealSheafData.ker_subschemeι _
  have : AlgebraicGeometry.IsClosedImmersion (S.w440371 i ≫ P.w679184 i hi) := inferInstance
  have w441061 : Scheme.Hom.ker (S'.w440371 i) = Scheme.Hom.ker (S.w440371 i ≫ P.w679184 i hi) := by
    rw [Scheme.Hom.ker_comp, hA, hA', w428092]
  have := AlgebraicGeometry.IsClosedImmersion.isIso_lift (S'.w440371 i)
    (S.w440371 i ≫ P.w679184 i hi) w441061
  refine ⟨asIso (AlgebraicGeometry.IsClosedImmersion.lift (S'.w440371 i)
    (S.w440371 i ≫ P.w679184 i hi) (le_of_eq w441061)), ?_⟩
  rw [asIso_hom, AlgebraicGeometry.IsClosedImmersion.lift_fac]

def w816540 (P : w405433 S S') (i : ℕ) (hi : i ≤ S'.v725453) :
    S.w917469 i ≅ S'.w917469 i :=
  (P.w235382 i hi).choose

@[reassoc (attr := simp)]
theorem w550333 (P : w405433 S S') (i : ℕ) (hi : i ≤ S'.v725453) :
    (P.w816540 i hi).hom ≫ S'.w440371 i = S.w440371 i ≫ P.w679184 i hi :=
  (P.w235382 i hi).choose_spec

@[reassoc]
theorem w677523 (P : w405433 S S') (i : ℕ) (hi : i < S'.v725453) :
    (P.w816540 (i + 1) hi).hom ≫ S'.w630109 i =
      S.w630109 i ≫ (P.w816540 i hi.le).hom := by
  have hmono : Mono (S'.w440371 i) := by
    rw [w534533.w856273]
    infer_instance
  rw [← cancel_mono (S'.w440371 i)]
  simp only [Category.assoc]
  rw [w550333 P i hi.le, w534533.w744473 S' i, ← Category.assoc,
    w550333 P (i + 1) hi, Category.assoc, P.w768486 i hi,
    ← Category.assoc, ← w534533.w744473 S i, Category.assoc]

theorem w107856 (P : w405433 S S') :
    (P.w816540 0 (Nat.zero_le _)).hom ≫ S'.w817913.hom = S.w817913.hom := by
  have key : ((P.w816540 0 (Nat.zero_le _)).hom ≫ S'.w817913.hom) ≫ S'.emb
      = S.w817913.hom ≫ S'.emb := by
    calc ((P.w816540 0 (Nat.zero_le _)).hom ≫ S'.w817913.hom) ≫ S'.emb
        = (P.w816540 0 (Nat.zero_le _)).hom ≫ (S'.w817913.hom ≫ S'.emb) := by
          rw [Category.assoc]
      _ = (P.w816540 0 (Nat.zero_le _)).hom ≫ (S'.w440371 0 ≫ S'.w481659.isoZero.hom) := by
          rw [S'.w258822]
      _ = ((P.w816540 0 (Nat.zero_le _)).hom ≫ S'.w440371 0) ≫ S'.w481659.isoZero.hom := by
          rw [Category.assoc]
      _ = (S.w440371 0 ≫ P.w679184 0 (Nat.zero_le _)) ≫ S'.w481659.isoZero.hom := by
          rw [P.w550333 0 (Nat.zero_le _)]
      _ = S.w440371 0 ≫ (P.w679184 0 (Nat.zero_le _) ≫ S'.w481659.isoZero.hom) := by
          rw [Category.assoc]
      _ = S.w440371 0 ≫ (S.w481659.isoZero.hom ≫ P.w664440) := by
          rw [P.w038456]
      _ = (S.w440371 0 ≫ S.w481659.isoZero.hom) ≫ P.w664440 := by
          rw [Category.assoc]
      _ = (S.w817913.hom ≫ S.emb) ≫ P.w664440 := by
          rw [S.w258822]
      _ = S.w817913.hom ≫ (S.emb ≫ P.w664440) := by
          rw [Category.assoc]
      _ = S.w817913.hom ≫ S'.emb := by
          rw [P.w902292]
  exact (cancel_mono S'.emb).mp key

private theorem w079303 {U V W : Scheme.{u}} (f : U ⟶ W) (g : V ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    (hle : Scheme.Hom.ker g ≤ Scheme.Hom.ker f) :
    Set.range ⇑f ⊆ Set.range ⇑g := by
  obtain ⟨e, he⟩ : ∃ e : U ⟶ V, e ≫ g = f :=
    ⟨AlgebraicGeometry.IsClosedImmersion.lift g f hle, by rw [IsClosedImmersion.lift_fac]⟩
  rintro y ⟨x, rfl⟩
  refine ⟨e.base x, ?_⟩
  have hx : ⇑(e ≫ g) x = ⇑f x := by rw [he]
  exact hx

private theorem w110658 {U W : Scheme.{u}} (h : U ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion h] :
    ((Scheme.Hom.ker h).support : Set ↥W) = Set.range ⇑h := by
  have w441061 : Scheme.Hom.ker ((Scheme.Hom.ker h).subschemeι) = Scheme.Hom.ker h :=
    Scheme.IdealSheafData.ker_subschemeι _
  have h1 : Set.range ⇑((Scheme.Hom.ker h).subschemeι)
      = ((Scheme.Hom.ker h).support : Set ↥W) :=
    Scheme.IdealSheafData.range_subschemeι _
  rw [← h1]
  exact Set.Subset.antisymm (w079303 _ h (le_of_eq w441061.symm))
    (w079303 h _ (le_of_eq w441061))

theorem w912116 (P : w405433 S S') (i : ℕ) (hi : i < S'.v725453) :
    ((S'.w558126 i).support : Set ↥(S'.v538031 i)) =
      ⇑(P.w679184 i hi.le) '' ((S.w558126 i).support : Set ↥(S.v538031 i)) := by
  have w513829 := P.w366638 i hi
  rw [w630929] at w513829
  have hI : ((S.w558126 i).support : Set ↥(S.v538031 i))
      = Set.range ⇑((S.w558126 i).subschemeι) := by
    have h2 := w110658 ((S.w558126 i).subschemeι)
    rwa [Scheme.IdealSheafData.ker_subschemeι] at h2
  have hcomp : ⇑((S.w558126 i).subschemeι ≫ P.w679184 i hi.le)
      = ⇑(P.w679184 i hi.le) ∘ ⇑((S.w558126 i).subschemeι) := rfl
  rw [w513829, w110658, hI, hcomp, Set.range_comp]

end w233207

end w405433

end w947660

end
