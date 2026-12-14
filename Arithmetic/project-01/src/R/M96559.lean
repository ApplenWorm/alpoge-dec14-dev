import Mathlib
import R.M61719
import R.M29553
import R.M21671
import R.M10459
import R.M28420
import R.M17238
import R.M88987
import R.M04054
import R.M49967
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

open scoped Classical

namespace w947660

namespace w461099

noncomputable def w029786 (T : w933046.{u}) (w573381 : T.v225906) : T.scheme.IdealSheafData :=
  @w460834 T.base _ _ T.scheme T.w011900 w573381.w921582 T.ideal T.mult

abbrev w821039 (T : w933046.{u}) : ℕ := w827359 T.mult

noncomputable def w616451 (T : w933046.{u}) (w573381 : T.v225906) :
    w302673.w308291 T :=
  w302673.w208896 T w573381.w921582 (w029786 T w573381) (w821039 T)

theorem w629497 (T : w933046.{u})
    (hft : LocallyOfFiniteType T.w011900) (W : T.scheme.IdealSheafData) (μ : ℕ)
    (h : ∃ D : w302673.w308291 T, w302673.w780449 T D hft W μ) :
    w302673.w780449 T (w302673.w208896 T hft W μ) hft W μ := by
  have he : w302673.w208896 T hft W μ = h.choose := dif_pos h
  rw [he]
  exact h.choose_spec

theorem w764050 (T : w933046.{u}) (w573381 : T.v225906)
    (h : ∃ D : w302673.w308291 T,
      w302673.w780449 T D w573381.w921582 (w029786 T w573381) (w821039 T)) :
    w302673.w780449 T (w616451 T w573381) w573381.w921582
      (w029786 T w573381) (w821039 T) :=
  w629497 T w573381.w921582 (w029786 T w573381) (w821039 T) h

@[reducible] noncomputable def w830995 (T : w933046.{u}) (w573381 : T.v225906) :
    (w616451 T w573381).v333875 ⟶ T.scheme :=
  (w616451 T w573381).w463622

theorem w668138 (T : w933046.{u}) (w573381 : T.v225906) :
    w830995 T w573381 = w533316 T.scheme (w616451 T w573381).w187987 := rfl

theorem w490376 (T : w933046.{u}) (w573381 : T.v225906) :
    Etale (w830995 T w573381) := by
  rw [w668138]
  exact w064621 T.scheme (w616451 T w573381).w187987

instance w278019 (T : w933046.{u}) (w573381 : T.v225906) :
    Etale (w830995 T w573381) :=
  w490376 T w573381

theorem w340016 (T : w933046.{u}) (w573381 : T.v225906) :
    AlgebraicGeometry.Smooth (w830995 T w573381) := by
  have : Etale (w830995 T w573381) := w490376 T w573381
  infer_instance

instance w230721 (T : w933046.{u}) (w573381 : T.v225906) :
    AlgebraicGeometry.Smooth (w830995 T w573381) :=
  w340016 T w573381

theorem w730756 (T : w933046.{u}) (w573381 : T.v225906) :
    AlgebraicGeometry.Flat (w830995 T w573381) := by
  have : Etale (w830995 T w573381) := w490376 T w573381
  infer_instance

instance w825438 (T : w933046.{u}) (w573381 : T.v225906) :
    AlgebraicGeometry.Flat (w830995 T w573381) :=
  w730756 T w573381

theorem w921887 (T : w933046.{u}) (w573381 : T.v225906) :
    LocallyOfFiniteType (w830995 T w573381) := by
  rw [w668138]
  exact w235089 T.scheme (w616451 T w573381).w187987

instance w993254 (T : w933046.{u}) (w573381 : T.v225906) :
    LocallyOfFiniteType (w830995 T w573381) :=
  w921887 T w573381

theorem w808207 (T : w933046.{u}) (w573381 : T.v225906)
    (h : w302673.w780449 T (w616451 T w573381) w573381.w921582
      (w029786 T w573381) (w821039 T)) :
    Surjective (w830995 T w573381) := by
  rw [w668138]
  exact w763726 T.scheme (w616451 T w573381).w187987 h.covers

@[reducible] noncomputable def w347473 (T : w933046.{u}) (w573381 : T.v225906) :
    (w616451 T w573381).v333875.IdealSheafData :=
  (w616451 T w573381).w065798

noncomputable def w679634 (T : w933046.{u}) (w573381 : T.v225906) : w933046.{u} :=
  (w616451 T w573381).v171233 (w029786 T w573381) (w821039 T)

@[simp] theorem w060810 (T : w933046.{u}) (w573381 : T.v225906) :
    (w679634 T w573381).scheme = (w616451 T w573381).v333875 := rfl

@[simp] theorem w130291 (T : w933046.{u}) (w573381 : T.v225906) :
    (w679634 T w573381).base = T.base := rfl

@[simp] theorem w020139 (T : w933046.{u}) (w573381 : T.v225906) :
    (w679634 T w573381).w011900 = w830995 T w573381 ≫ T.w011900 := rfl

@[simp] theorem w505759 (T : w933046.{u}) (w573381 : T.v225906) :
    (w679634 T w573381).ideal = (w029786 T w573381).comap (w830995 T w573381) := rfl

@[simp] theorem w435549 (T : w933046.{u}) (w573381 : T.v225906) :
    (w679634 T w573381).mult = w821039 T := rfl

@[simp] theorem w921536 (T : w933046.{u}) (w573381 : T.v225906) :
    (w679634 T w573381).boundary = T.boundary.map (fun D => D.comap (w830995 T w573381)) := rfl

@[simp] theorem w701709 (T : w933046.{u}) (w573381 : T.v225906) :
    (w679634 T w573381).dim = w217395 (w616451 T w573381).v333875 := rfl

noncomputable def w381094 (T : w933046.{u}) (w573381 : T.v225906) (hinv : w863653.{u})
    (rc : ∀ S : w933046.{u}, S.dim ≤ T.dim → ℕ → S.v623521) :
    w519411 (w679634 T w573381).w011900 (w679634 T w573381).ideal
      (w679634 T w573381).mult (w679634 T w573381).boundary :=
  w302673.w172145 hinv T rc (w679634 T w573381) (w347473 T w573381)

theorem w433063 (T : w933046.{u}) (w573381 : T.v225906) (hinv : w863653.{u})
    (rc : ∀ S : w933046.{u}, S.dim ≤ T.dim → ℕ → S.v623521) :
    w381094 T w573381 hinv rc =
      w302673.w172145 hinv T rc (w679634 T w573381) (w347473 T w573381) := rfl

theorem w900510 {T S : w933046.{u}} (φ : S.scheme ⟶ T.scheme)
    (s : w519411 S.w011900 S.ideal S.mult S.boundary) {d : w389887 T.scheme}
    (hd : w302673.v478784 T S φ s = some d) :
    w095652 φ s.tow389887.v751272 d.v751272 := by
  by_cases hex : ∃ e : w389887 T.scheme, w095652 φ s.tow389887.v751272 e.v751272
  · have he : w302673.v478784 T S φ s = some hex.choose := dif_pos hex
    rw [he] at hd
    have h2 : hex.choose = d := Option.some.inj hd
    exact h2 ▸ hex.choose_spec
  · have he : w302673.v478784 T S φ s = none := dif_neg hex
    rw [he] at hd
    simp at hd

theorem w515469 {T S : w933046.{u}} (φ : S.scheme ⟶ T.scheme)
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (h : ∃ d : w389887 T.scheme, w095652 φ s.tow389887.v751272 d.v751272) :
    ∃ d : w389887 T.scheme, w302673.v478784 T S φ s = some d :=
  ⟨h.choose, dif_pos h⟩

theorem w799315 {T S : w933046.{u}} (φ : S.scheme ⟶ T.scheme)
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (h : ¬ ∃ d : w389887 T.scheme, w095652 φ s.tow389887.v751272 d.v751272) :
    w302673.v478784 T S φ s = none :=
  dif_neg h

theorem w732406 (T : w933046.{u}) (d : w389887 T.scheme)
    (h : d.w817765 T.w011900 T.ideal T.mult T.boundary) :
    w302673.w830011 T d =
      (d.w796055 T.w011900 T.ideal T.mult T.boundary h).w134221 :=
  dif_pos h

theorem w669315 (T : w933046.{u}) (d : w389887 T.scheme)
    (h : ¬ d.w817765 T.w011900 T.ideal T.mult T.boundary) :
    w302673.w830011 T d = w302673.w571535 T :=
  dif_neg h

theorem w279951 (T : w933046.{u}) (d : w389887 T.scheme)
    (h : d.w817765 T.w011900 T.ideal T.mult T.boundary) :
    (w302673.w830011 T d).tow129261 = d.v751272 := by
  rw [w732406 T d h,
    w389887.w053695]

theorem w488186 (hinv : w863653.{u}) (T : w933046.{u})
    (rc : ∀ S : w933046.{u}, S.dim ≤ T.dim → ℕ → S.v623521) (w573381 : T.v225906)
    (w713276 : w185976 T.ideal T.mult ≠ ∅)
    (w516726 : (w302673.v064459 T).v225906) (d : w389887 T.scheme)
    (hd : w302673.v478784 (w302673.v064459 T)
        (w679634 (w302673.v064459 T) w516726)
        (w830995 (w302673.v064459 T) w516726)
        (w381094 (w302673.v064459 T) w516726 hinv rc) = some d) :
    w302673.v746049 hinv T rc = w302673.w830011 T d := by
  have key : w302673.w770233 hinv T rc w573381 = w302673.w830011 T d := by
    show (match w302673.v478784 (w302673.v064459 T)
            (w679634 (w302673.v064459 T) w516726)
            (w830995 (w302673.v064459 T) w516726)
            (w381094 (w302673.v064459 T) w516726 hinv rc) with
          | some e => w302673.w830011 T e
          | none => w302673.w571535 T) = w302673.w830011 T d
    rw [hd]
  unfold w302673.v746049
  rw [dif_pos w573381, if_neg w713276, key]

theorem w943089 (hinv : w863653.{u}) (T : w933046.{u})
    (rc : ∀ S : w933046.{u}, S.dim ≤ T.dim → ℕ → S.v623521) (w573381 : T.v225906)
    (w713276 : w185976 T.ideal T.mult ≠ ∅)
    (w516726 : (w302673.v064459 T).v225906) (d : w389887 T.scheme)
    (hd : w302673.v478784 (w302673.v064459 T)
        (w679634 (w302673.v064459 T) w516726)
        (w830995 (w302673.v064459 T) w516726)
        (w381094 (w302673.v064459 T) w516726 hinv rc) = some d)
    (hm : d.w817765 T.w011900 T.ideal T.mult T.boundary) :
    w302673.v746049 hinv T rc =
      (d.w796055 T.w011900 T.ideal T.mult T.boundary hm).w134221 := by
  rw [w488186 hinv T rc w573381 w713276 w516726 d hd, w732406 T d hm]

theorem w340910 (hinv : w863653.{u}) (T : w933046.{u})
    (rc : ∀ S : w933046.{u}, S.dim ≤ T.dim → ℕ → S.v623521) (w573381 : T.v225906)
    (w713276 : w185976 T.ideal T.mult ≠ ∅)
    (w516726 : (w302673.v064459 T).v225906)
    (hd : w302673.v478784 (w302673.v064459 T)
        (w679634 (w302673.v064459 T) w516726)
        (w830995 (w302673.v064459 T) w516726)
        (w381094 (w302673.v064459 T) w516726 hinv rc) = none) :
    w302673.v746049 hinv T rc = w302673.w571535 T := by
  have key : w302673.w770233 hinv T rc w573381 = w302673.w571535 T := by
    show (match w302673.v478784 (w302673.v064459 T)
            (w679634 (w302673.v064459 T) w516726)
            (w830995 (w302673.v064459 T) w516726)
            (w381094 (w302673.v064459 T) w516726 hinv rc) with
          | some e => w302673.w830011 T e
          | none => w302673.w571535 T) = w302673.w571535 T
    rw [hd]
  unfold w302673.v746049
  rw [dif_pos w573381, if_neg w713276, key]

@[simp] theorem w515385 (T : w933046.{u}) :
    (w302673.w571535 T).length = 0 :=
  w355629 T.w011900 T.ideal T.mult T.boundary

section Append

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem w678428 (s : w519411 p I m E) (d : w389887 (s.obj s.length))
    (h : d.w817765 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    w302673.w781945 s d =
      some (d.w796055 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) h) :=
  dif_pos h

theorem w946378 (s : w519411 p I m E) (d : w389887 (s.obj s.length))
    (h : ¬ d.w817765 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    w302673.w781945 s d = none :=
  dif_neg h

theorem w598947 (hinv : w863653.{u}) (s : w519411 p I m E)
    (d : w389887 (s.obj s.length))
    (h : d.w817765 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    w302673.w016151 hinv s d =
      s.v986445 (d.w796055 (s.proj s.length ≫ p) (s.ideal s.length) m
        (s.boundary s.length) h) hinv := by
  have hr := w678428 s d h
  show (match w302673.w781945 s d with
        | some t => s.v986445 t hinv
        | none => s) = _
  rw [hr]

theorem w718731 (hinv : w863653.{u}) (s : w519411 p I m E)
    (d : w389887 (s.obj s.length))
    (h : ¬ d.w817765 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :
    w302673.w016151 hinv s d = s := by
  have hr := w946378 s d h
  show (match w302673.w781945 s d with
        | some t => s.v986445 t hinv
        | none => s) = _
  rw [hr]

end Append

noncomputable def w187242 (S : w933046.{u})
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) : w933046.{u} :=
  w302673.w280392 S s hft extra keep

@[simp] theorem w195418 (S : w933046.{u})
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (w187242 S s hft extra keep).scheme = s.obj s.length := rfl

@[simp] theorem w218998 (S : w933046.{u})
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (w187242 S s hft extra keep).mult = w827359 S.mult := rfl

@[simp] theorem w007961 (S : w933046.{u})
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (w187242 S s hft extra keep).boundary = extra ++ (s.boundary s.length).drop keep := rfl

theorem w273132 (S : w933046.{u})
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (w187242 S s hft extra keep).w011900 = s.proj s.length ≫ S.w011900 := rfl

theorem w960554 (hinv : w863653.{u}) (T : w933046.{u})
    (rc : ∀ S : w933046.{u}, S.dim ≤ T.dim → ℕ → S.v623521) (S : w933046.{u})
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (w514083 : ℕ)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (hdim : (w187242 S s hft extra keep).dim ≤ T.dim) :
    w302673.w562648 hinv T rc S s extra keep w514083 =
      w302673.w016151 hinv s
        (w389887.w572565 (rc (w187242 S s hft extra keep) hdim w514083).tow129261) := by
  unfold w302673.w562648
  rw [dif_pos hft]
  exact dif_pos hdim

theorem w706043 (hinv : w863653.{u}) (T : w933046.{u})
    (rc : ∀ S : w933046.{u}, S.dim ≤ T.dim → ℕ → S.v623521) (S : w933046.{u})
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (w514083 : ℕ)
    (hft : ¬ LocallyOfFiniteType (s.proj s.length ≫ S.w011900)) :
    w302673.w562648 hinv T rc S s extra keep w514083 = s := by
  unfold w302673.w562648
  exact dif_neg hft

theorem w714517 (hinv : w863653.{u}) (T : w933046.{u})
    (rc : ∀ S : w933046.{u}, S.dim ≤ T.dim → ℕ → S.v623521) (S : w933046.{u})
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (w514083 : ℕ)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (hdim : ¬ (w187242 S s hft extra keep).dim ≤ T.dim) :
    w302673.w562648 hinv T rc S s extra keep w514083 = s := by
  unfold w302673.w562648
  rw [dif_pos hft]
  exact dif_neg hdim

@[simp] theorem w065790 (hinv : w863653.{u}) (T : w933046.{u})
    (rc : ∀ S : w933046.{u}, S.dim ≤ T.dim → ℕ → S.v623521) (S : w933046.{u}) :
    w302673.w080757 hinv T rc S 0 =
      w819959 S.w011900 S.ideal S.mult S.boundary := rfl

theorem w526323 (hinv : w863653.{u}) (T : w933046.{u})
    (rc : ∀ S : w933046.{u}, S.dim ≤ T.dim → ℕ → S.v623521) (S : w933046.{u}) (j : ℕ) :
    w302673.w080757 hinv T rc S (j + 1) =
      w302673.w562648 hinv T rc S (w302673.w080757 hinv T rc S j) [] 0 j := rfl

theorem w227931 (hinv : w863653.{u}) (T : w933046.{u})
    (rc : ∀ S : w933046.{u}, S.dim ≤ T.dim → ℕ → S.v623521) (S : w933046.{u})
    (H : S.scheme.IdealSheafData) :
    w302673.w172145 hinv T rc S H =
      w302673.w562648 hinv T rc S
        (w302673.w080757 hinv T rc S S.boundary.length)
        [w302673.w850510 (w302673.w080757 hinv T rc S S.boundary.length) H]
        S.boundary.length 0 := rfl

end w461099

end w947660
