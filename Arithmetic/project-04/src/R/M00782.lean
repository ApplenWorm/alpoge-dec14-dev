import Mathlib
import R.M61719
import R.M66304
import R.M09965
import R.M83154
import R.M28136
import R.M17658
import R.M88987
import R.M49967
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

structure w462905 {X' X : Scheme.{u}} (g : X' ⟶ X)
    (t : w129261 X') (s : w129261 X) where
  comp : ∀ i : ℕ, i ≤ t.length → (t.v482225 i ⟶ s.v482225 i)
  comp_zero : comp 0 (Nat.zero_le _) ≫ s.isoZero.hom = t.isoZero.hom ≫ g
  pullback : ∀ i : ℕ, ∀ hi : i < t.length,
    IsPullback (comp (i + 1) hi) (t.w058096 i) (s.w058096 i) (comp i hi.le)
  length_eq : t.length = s.length
  center_eq : ∀ i : ℕ, ∀ hi : i < t.length,
    t.center i = (s.center i).comap (comp i hi.le)

namespace w462905

variable {X' X : Scheme.{u}} {g : X' ⟶ X} {t : w129261 X'} {s : w129261 X}

theorem w414253 (D : w462905 g t s) : w095652 g t s :=
  ⟨D.length_eq, D.comp, D.comp_zero, D.pullback, D.center_eq⟩

theorem w363036 (D : w462905 g t s) :
    D.comp 0 (Nat.zero_le _) = t.isoZero.hom ≫ g ≫ s.isoZero.inv := by
  rw [← Category.assoc, ← D.comp_zero, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem w304013 {W₁ W₂ W₃ w921259 : Scheme.{u}}
    {fst : W₁ ⟶ W₂} {snd : W₁ ⟶ W₃} {f : W₂ ⟶ w921259} {gg : W₃ ⟶ w921259}
    (sq : IsPullback fst snd f gg) (hf : AlgebraicGeometry.Flat f) :
    AlgebraicGeometry.Flat snd :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) sq hf

theorem w147227 [AlgebraicGeometry.Flat g] (D : w462905 g t s)
    (i : ℕ) (hi : i ≤ t.length) : AlgebraicGeometry.Flat (D.comp i hi) := by
  revert hi
  induction i with
  | zero =>
      intro hi
      have sq : IsPullback t.isoZero.hom (D.comp 0 hi) g s.isoZero.hom :=
        IsPullback.of_horiz_isIso ⟨D.comp_zero.symm⟩
      exact w304013 sq inferInstance
  | succ j ih =>
      intro hi
      have hjl : j < t.length := hi
      exact w304013 (D.pullback j hjl).flip (ih hjl.le)

theorem v099148 [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g]
    (D : w462905 g t s) (i : ℕ) (hi : i ≤ t.length) :
    AlgebraicGeometry.Surjective (D.comp i hi) :=
  (w932230 g t s t.length D.comp D.comp_zero D.pullback i hi).2

end w462905

noncomputable def w095652.w071544 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : w129261 X'} {s : w129261 X} (h : w095652 g t s) :
    w462905 g t s where
  comp := h.2.choose
  comp_zero := h.2.choose_spec.1
  pullback := h.2.choose_spec.2.1
  length_eq := h.v563265
  center_eq := h.2.choose_spec.2.2

theorem w519411.w323744 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (t : w519411 p I m E) {i : ℕ} (hi : i ≤ t.length) :
    i ≤ t.w134221.tow129261.length := by
  rw [w519411.w083339, w389887.w390034]
  exact hi

theorem w519411.w607719 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (t : w519411 p I m E) {i : ℕ} (hi : i < t.length) :
    i < t.w134221.tow129261.length := by
  rw [w519411.w083339, w389887.w390034]
  exact hi

section Data

variable {k : Type u} [Field k] {X' X : Scheme.{u}} {q : X' ⟶ Spec (CommRingCat.of k)}
  {g : X' ⟶ X} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {d : w389887 X}

def w519411.w801590
    (t : w519411 q (I.comap g) m (E.map fun A => A.comap g))
    (D : w462905 g t.w134221.tow129261 d.v751272)
    (i : ℕ) (hi : i ≤ t.length) : t.obj i ⟶ d.obj i :=
  D.comp i (t.w323744 hi)

theorem w519411.w271425
    (t : w519411 q (I.comap g) m (E.map fun A => A.comap g))
    (D : w462905 g t.w134221.tow129261 d.v751272)
    (i : ℕ) (hi : i ≤ t.length) :
    t.w801590 D i hi = D.comp i (t.w323744 hi) := rfl

theorem w519411.w783104
    (t : w519411 q (I.comap g) m (E.map fun A => A.comap g))
    (D : w462905 g t.w134221.tow129261 d.v751272) :
    t.w801590 D 0 (Nat.zero_le _) ≫ d.isoZero.hom = t.isoZero.hom ≫ g :=
  D.comp_zero

theorem w519411.w721073 [AlgebraicGeometry.Flat g]
    (t : w519411 q (I.comap g) m (E.map fun A => A.comap g))
    (D : w462905 g t.w134221.tow129261 d.v751272)
    (i : ℕ) (hi : i ≤ t.length) : AlgebraicGeometry.Flat (t.w801590 D i hi) := by
  rw [w519411.w271425]
  exact D.w147227 i (t.w323744 hi)

theorem w519411.w322370 [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g]
    (t : w519411 q (I.comap g) m (E.map fun A => A.comap g))
    (D : w462905 g t.w134221.tow129261 d.v751272)
    (i : ℕ) (hi : i ≤ t.length) : AlgebraicGeometry.Surjective (t.w801590 D i hi) := by
  rw [w519411.w271425]
  exact D.v099148 i (t.w323744 hi)

theorem w519411.w984669
    (t : w519411 q (I.comap g) m (E.map fun A => A.comap g))
    (D : w462905 g t.w134221.tow129261 d.v751272) :
    t.length = d.length := by
  have h := D.length_eq
  rw [w519411.w083339] at h
  simpa only [w389887.w390034] using h

theorem w519411.w198903
    (t : w519411 q (I.comap g) m (E.map fun A => A.comap g))
    (D : w462905 g t.w134221.tow129261 d.v751272)
    (i : ℕ) (hi : i < t.length) :
    IsPullback (t.w801590 D (i + 1) (show i + 1 ≤ t.length from hi)) (t.map i) (d.map i)
      (t.w801590 D i hi.le) := by
  have h := D.pullback i (t.w607719 hi)
  rw [w519411.w717568, w389887.w901122] at h
  exact h

theorem w519411.w902337
    (t : w519411 q (I.comap g) m (E.map fun A => A.comap g))
    (D : w462905 g t.w134221.tow129261 d.v751272)
    (i : ℕ) (hi : i < t.length) :
    t.w801590 D (i + 1) (show i + 1 ≤ t.length from hi) ≫ d.map i =
      t.map i ≫ t.w801590 D i hi.le :=
  (t.w198903 D i hi).w

theorem w519411.w243046
    (t : w519411 q (I.comap g) m (E.map fun A => A.comap g))
    (D : w462905 g t.w134221.tow129261 d.v751272)
    (i : ℕ) (hi : i < t.length) :
    t.center i = (d.center i).comap (t.w801590 D i hi.le) :=
  D.center_eq i (t.w607719 hi)

theorem w519411.w321143
    (t : w519411 q (I.comap g) m (E.map fun A => A.comap g))
    (D : w462905 g t.w134221.tow129261 d.v751272)
    (i : ℕ) (hi : i < t.length) :
    w642662 (t.map i) (t.center i) =
      (w642662 (d.map i) (d.center i)).comap
        (t.w801590 D (i + 1) (show i + 1 ≤ t.length from hi)) := by
  have hc : t.center i = (d.center i).comap (t.w801590 D i hi.le) := t.w243046 D i hi
  have hsq : t.w801590 D (i + 1) (show i + 1 ≤ t.length from hi) ≫ d.map i =
      t.map i ≫ t.w801590 D i hi.le := t.w902337 D i hi
  rw [w319826, w319826, hc, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, hsq]

theorem w519411.w311106
    (t : w519411 q (I.comap g) m (E.map fun A => A.comap g))
    (D : w462905 g t.w134221.tow129261 d.v751272)
    (w157548 : ∀ i < d.length, ∃ B : (d.obj (i + 1)).IdealSheafData,
      w642662 (d.map i) (d.center i) ^ m * B =
        (d.w152738 I m i).comap (d.map i))
    (i : ℕ) (hi : i ≤ t.length) :
    t.ideal i = (d.w152738 I m i).comap (t.w801590 D i hi) := by
  revert hi
  induction i with
  | zero =>
      intro hi
      have h0 : t.w801590 D 0 hi ≫ d.isoZero.hom = t.isoZero.hom ≫ g := t.w783104 D
      rw [t.w263128, d.w987355 I m, ← Scheme.IdealSheafData.comap_comp,
        ← Scheme.IdealSheafData.comap_comp, h0]
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have w080892 : j < d.length := by
        have hlen := t.w984669 D
        omega
      have hct : w642662 (d.map j) (d.center j) ^ m * d.w152738 I m (j + 1) =
          (d.w152738 I m j).comap (d.map j) :=
        d.w212573 I m j (w157548 j w080892)
      have w647923 : w642662 (t.map j) (t.center j) =
          (w642662 (d.map j) (d.center j)).comap (t.w801590 D (j + 1) hi) :=
        t.w321143 D j hj
      have hcomp : t.w801590 D (j + 1) hi ≫ d.map j = t.map j ≫ t.w801590 D j hj.le :=
        t.w902337 D j hj
      have w680186 : t.ideal j = (d.w152738 I m j).comap (t.w801590 D j hj.le) := ih hj.le
      have hsucc : w642662 (t.map j) (t.center j) ^ m * t.ideal (j + 1) =
          (t.ideal j).comap (t.map j) := t.w723795 j hj
      have main : w642662 (t.map j) (t.center j) ^ m *
          (d.w152738 I m (j + 1)).comap (t.w801590 D (j + 1) hi) =
          w642662 (t.map j) (t.center j) ^ m * t.ideal (j + 1) := by
        rw [hsucc, w680186, w647923, ← Scheme.IdealSheafData.w074049,
          ← Scheme.IdealSheafData.w918994, hct, ← Scheme.IdealSheafData.comap_comp,
          ← Scheme.IdealSheafData.comap_comp, hcomp]
      exact (((w861720
        (t.w422292 j hj)).pow m).w345241 main).symm

theorem w519411.w285297 [AlgebraicGeometry.Flat g]
    (t : w519411 q (I.comap g) m (E.map fun A => A.comap g))
    (D : w462905 g t.w134221.tow129261 d.v751272)
    (w070265 : ∀ i ≤ d.length, IsLocallyNoetherian (d.obj i))
    (w744165 : ∀ i ≤ t.length, IsLocallyNoetherian (t.obj i))
    (i : ℕ) (hi : i ≤ t.length) :
    t.boundary i = (d.w512112 E i).map (fun A => A.comap (t.w801590 D i hi)) := by
  revert hi
  induction i with
  | zero =>
      intro hi
      have h0 : t.w801590 D 0 hi ≫ d.isoZero.hom = t.isoZero.hom ≫ g := t.w783104 D
      have key : ∀ A : X.IdealSheafData,
          (A.comap g).comap t.isoZero.hom =
            (A.comap d.isoZero.hom).comap (t.w801590 D 0 hi) := by
        intro A
        rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h0]
      rw [w519411.boundary_zero, w389887.w388749]
      simp only [List.map_map, Function.comp_def, key]
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have hlen : t.length = d.length := t.w984669 D
      have w080892 : j < d.length := by omega
      have : IsLocallyNoetherian (d.obj (j + 1)) := w070265 (j + 1) w080892
      have : IsLocallyNoetherian (t.obj (j + 1)) := w744165 (j + 1) hi
      have : AlgebraicGeometry.Flat (t.w801590 D j hj.le) := t.w721073 D j hj.le
      have hst : ∀ A : (d.obj j).IdealSheafData,
          w138317 (t.map j) (t.center j) (A.comap (t.w801590 D j hj.le)) =
            (w138317 (d.map j) (d.center j) A).comap (t.w801590 D (j + 1) hi) := by
        intro A
        have h := w711354 (d.map j)
          (t.w801590 D j hj.le) (t.map j) (t.w801590 D (j + 1) hi)
          (t.w198903 D j hj) (d.center j) A (d.w422292 j w080892)
        rw [h, t.w243046 D j hj]
      have w647923 : w642662 (t.map j) (t.center j) =
          (w642662 (d.map j) (d.center j)).comap (t.w801590 D (j + 1) hi) :=
        t.w321143 D j hj
      rw [t.w014886 j hj, ih hj.le, d.w107889 E j]
      simp only [List.map_append, List.map_map, List.map_cons, List.map_nil,
        Function.comp_def, hst, w647923]

end Data

end w947660

end
