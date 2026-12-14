import Mathlib
import R.M61719
import R.M66304
import R.M97060
import R.M29553
import R.M21671
import R.M80962
import R.M10459
import R.M91027
import R.M28420
import R.M88987
import R.M04054
import R.M49967
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open scoped Classical

noncomputable section

namespace w947660

namespace w302673

def w571535 (T : w933046.{u}) : T.v623521 :=
  (w819959 T.w011900 T.ideal T.mult T.boundary).w134221

def w692866 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ) {U : X.Opens} {n : ℕ}
    (c : w624375 p U n) (j : Fin n) : Prop :=
  c.w230504 {j} ≤ w360251 (w054139 k p I m) U

structure w308291 (T : w933046.{u}) : Type (u + 1) where
  idx : Type u
  w789441 : Finite idx
  w187987 : idx → T.scheme.Opens
  w083489 : (i : idx) → (w187987 i).toScheme.IdealSheafData

instance w719101 {T : w933046.{u}} (D : w308291 T) : Finite D.idx :=
  D.w789441

structure w780449 (T : w933046.{u}) (D : w308291 T)
    (hft : LocallyOfFiniteType T.w011900) (W : T.scheme.IdealSheafData) (μ : ℕ) : Prop where
  covers : iSup D.w187987 = ⊤
  w949835 : ∀ i : D.idx, IsAffineOpen (D.w187987 i)
  dichotomy : ∀ i : D.idx,
    (Disjoint (w185976 W μ) ((D.w187987 i : T.scheme.Opens) : Set ↥T.scheme) ∧
      D.w083489 i = ⊤) ∨
    (∃ (n : ℕ) (c : w624375 T.w011900 (D.w187987 i) n) (j : Fin n),
      D.w083489 i = c.w230504 {j} ∧
        @w692866 T.base _ T.scheme T.w011900 hft W μ (D.w187987 i) n c j)

def w460756 (T : w933046.{u}) : w308291 T where
  idx := PUnit.{u + 1}
  w789441 := inferInstance
  w187987 := fun _ => ⊤
  w083489 := fun _ => ⊤

def w208896 (T : w933046.{u}) (hft : LocallyOfFiniteType T.w011900)
    (W : T.scheme.IdealSheafData) (μ : ℕ) : w308291 T :=
  if h : ∃ D : w308291 T, w780449 T D hft W μ then h.choose else w460756 T

def w308291.v333875 {T : w933046.{u}} (D : w308291 T) : Scheme.{u} :=
  w850701 T.scheme D.w187987

def w308291.w463622 {T : w933046.{u}} (D : w308291 T) : D.v333875 ⟶ T.scheme :=
  w533316 T.scheme D.w187987

def w308291.ι {T : w933046.{u}} (D : w308291 T) (i : D.idx) :
    (D.w187987 i).toScheme ⟶ D.v333875 :=
  Sigma.ι (fun i => (D.w187987 i).toScheme) i

def w308291.w065798 {T : w933046.{u}} (D : w308291 T) : D.v333875.IdealSheafData :=
  ⨅ i : D.idx, w896909 (D.ι i) (D.w083489 i)

def w308291.v171233 {T : w933046.{u}} (D : w308291 T) (W : T.scheme.IdealSheafData)
    (μ : ℕ) : w933046.{u} where
  base := T.base
  instField := T.instField
  scheme := D.v333875
  w011900 := D.w463622 ≫ T.w011900
  ideal := W.comap D.w463622
  mult := μ
  boundary := T.boundary.map (fun w385141 => w385141.comap D.w463622)

section w679630

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def w664967 (s : w519411 p I m E) (H : X.IdealSheafData) :
    (i : ℕ) → (s.obj i).IdealSheafData
  | 0 => H.comap s.isoZero.hom
  | i + 1 => w138317 (s.map i) (s.center i) (w664967 s H i)

theorem w893968 (s : w519411 p I m E) (H : X.IdealSheafData) :
    w664967 s H 0 = H.comap s.isoZero.hom := rfl

theorem w481804 (s : w519411 p I m E) (H : X.IdealSheafData) (i : ℕ) :
    w664967 s H (i + 1) =
      w138317 (s.map i) (s.center i) (w664967 s H i) := rfl

def w850510 (s : w519411 p I m E) (H : X.IdealSheafData) :
    (s.obj s.length).IdealSheafData :=
  w664967 s H s.length

theorem w205838 (s : w519411 p I m E) (H : X.IdealSheafData) :
    w850510 s H = w664967 s H s.length := rfl

def w781945 (s : w519411 p I m E) (d : w389887 (s.obj s.length)) :
    Option (w519411 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :=
  if h : d.w817765 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) then
    some (d.w796055 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) h)
  else
    none

def w016151 (hinv : w863653.{u}) (s : w519411 p I m E)
    (d : w389887 (s.obj s.length)) : w519411 p I m E :=
  match w781945 s d with
  | some t => s.v986445 t hinv
  | none => s

end w679630

def w581685 (S : w933046.{u}) (hft : LocallyOfFiniteType S.w011900) :
    S.scheme.IdealSheafData :=
  @w460834 S.base _ _ S.scheme S.w011900 hft S.ideal S.mult

def w280392 (S : w933046.{u})
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) : w933046.{u} where
  base := S.base
  instField := S.instField
  scheme := s.obj s.length
  w011900 := s.proj s.length ≫ S.w011900
  ideal :=
    @w460834 S.base _ _ (s.obj s.length) (s.proj s.length ≫ S.w011900) hft
      (s.ideal s.length) S.mult
  mult := w827359 S.mult
  boundary := extra ++ (s.boundary s.length).drop keep

def w562648 (hinv : w863653.{u}) (T : w933046.{u})
    (rc : ∀ S : w933046.{u}, S.dim ≤ T.dim → ℕ → S.v623521)
    (S : w933046.{u}) (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (w514083 : ℕ) :
    w519411 S.w011900 S.ideal S.mult S.boundary :=
  if hft : LocallyOfFiniteType (s.proj s.length ≫ S.w011900) then
    if hdim : (w280392 S s hft extra keep).dim ≤ T.dim then
      w016151 hinv s
        (w389887.w572565 (rc (w280392 S s hft extra keep) hdim w514083).tow129261)
    else s
  else s

def w080757 (hinv : w863653.{u}) (T : w933046.{u})
    (rc : ∀ S : w933046.{u}, S.dim ≤ T.dim → ℕ → S.v623521) (S : w933046.{u}) :
    ℕ → w519411 S.w011900 S.ideal S.mult S.boundary
  | 0 => w819959 S.w011900 S.ideal S.mult S.boundary
  | j + 1 => w562648 hinv T rc S (w080757 hinv T rc S j) [] 0 j

def w172145 (hinv : w863653.{u}) (T : w933046.{u})
    (rc : ∀ S : w933046.{u}, S.dim ≤ T.dim → ℕ → S.v623521) (S : w933046.{u})
    (H : S.scheme.IdealSheafData) : w519411 S.w011900 S.ideal S.mult S.boundary :=
  w562648 hinv T rc S (w080757 hinv T rc S S.boundary.length)
    [w850510 (w080757 hinv T rc S S.boundary.length) H] S.boundary.length 0

def v478784 (T S : w933046.{u}) (φ : S.scheme ⟶ T.scheme)
    (s : w519411 S.w011900 S.ideal S.mult S.boundary) :
    Option (w389887 T.scheme) :=
  if h : ∃ d : w389887 T.scheme,
      w095652 φ s.tow389887.v751272 d.v751272 then
    some h.choose
  else
    none

def w830011 (T : w933046.{u}) (d : w389887 T.scheme) : T.v623521 :=
  if h : d.w817765 T.w011900 T.ideal T.mult T.boundary then
    (d.w796055 T.w011900 T.ideal T.mult T.boundary h).w134221
  else
    w571535 T

def v064459 (T : w933046.{u}) : w933046.{u} :=
  T.w430183 (T.boundary.filter (fun D => decide (D ≠ ⊤)))

theorem w089072 (T : w933046.{u}) :
    v064459 T = T.w430183 (T.boundary.filter (fun D => decide (D ≠ ⊤))) := rfl

@[simp] theorem w721252 (T : w933046.{u}) : (v064459 T).base = T.base := rfl

@[simp] theorem w827065 (T : w933046.{u}) : (v064459 T).scheme = T.scheme := rfl

@[simp] theorem w239551 (T : w933046.{u}) : (v064459 T).w011900 = T.w011900 := rfl

@[simp] theorem w719980 (T : w933046.{u}) : (v064459 T).ideal = T.ideal := rfl

@[simp] theorem w208719 (T : w933046.{u}) : (v064459 T).mult = T.mult := rfl

@[simp] theorem w371956 (T : w933046.{u}) : (v064459 T).dim = T.dim := rfl

theorem w157466 (T : w933046.{u}) :
    (v064459 T).boundary = T.boundary.filter (fun D => decide (D ≠ ⊤)) := rfl

def w770233 (hinv : w863653.{u}) (T : w933046.{u})
    (rc : ∀ S : w933046.{u}, S.dim ≤ T.dim → ℕ → S.v623521) (w573381 : T.v225906) : T.v623521 :=
  have hft : LocallyOfFiniteType (v064459 T).w011900 := w573381.w921582
  let W := w581685 (v064459 T) hft
  let μ := w827359 (v064459 T).mult
  let D := w208896 (v064459 T) hft W μ
  let S := D.v171233 W μ
  match v478784 (v064459 T) S D.w463622 (w172145 hinv (v064459 T) rc S D.w065798) with
  | some d => w830011 T d
  | none => w571535 T

def v746049 (hinv : w863653.{u}) (T : w933046.{u})
    (rc : ∀ S : w933046.{u}, S.dim ≤ T.dim → ℕ → S.v623521) : T.v623521 :=
  if w573381 : T.v225906 then
    if w185976 T.ideal T.mult = ∅ then w571535 T else w770233 hinv T rc w573381
  else
    w571535 T

theorem w445366 (hinv : w863653.{u}) (T : w933046.{u})
    (rc : ∀ S : w933046.{u}, S.dim ≤ T.dim → ℕ → S.v623521) (w573381 : T.v225906)
    (h : w185976 T.ideal T.mult = ∅) : v746049 hinv T rc = w571535 T := by
  unfold v746049
  rw [dif_pos w573381, if_pos h]

def w718959 (hinv : w863653.{u}) :
    ∀ T : w933046.{u}, (∀ S : w933046.{u}, S.dim ≤ T.dim → ℕ → S.v623521) → T.v623521 :=
  fun T rc => v746049 hinv T rc

end w302673

end w947660

end
