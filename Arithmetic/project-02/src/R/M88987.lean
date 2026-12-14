import Mathlib
import R.M98547
import R.M66304
import R.M97060
import R.M29553
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

namespace w947660

structure w389887 (X : Scheme.{u}) : Type (u + 1) where
  length : ℕ
  obj : ℕ → Scheme.{u}
  map : ∀ i : ℕ, obj (i + 1) ⟶ obj i
  isoZero : obj 0 ≅ X
  center : ∀ i : ℕ, (obj i).IdealSheafData
  w422292 : ∀ i, i < length → w718279 (map i) (center i)

namespace w389887

variable {X : Scheme.{u}}

def proj (d : w389887 X) : ∀ i : ℕ, d.obj i ⟶ X
  | 0 => d.isoZero.hom
  | (i + 1) => d.map i ≫ proj d i

@[simp]
theorem v161519 (d : w389887 X) : proj d 0 = d.isoZero.hom := rfl

@[simp]
theorem w375097 (d : w389887 X) (i : ℕ) :
    proj d (i + 1) = d.map i ≫ proj d i := rfl

private def w337720 (d : w389887 X) (i : ℕ) : ∀ k : ℕ, d.obj (i + k) ⟶ d.obj i
  | 0 => 𝟙 (d.obj i)
  | (k + 1) => d.map (i + k) ≫ w337720 d i k

private def w730377 (d : w389887 X) {i j : ℕ} (h : i ≤ j) : d.obj j ⟶ d.obj i :=
  eqToHom (congrArg d.obj (Nat.add_sub_cancel' h).symm) ≫ w337720 d i (j - i)

private theorem w267776 (d : w389887 X) (i k : ℕ)
    (h : d.obj i = d.obj (i + k)) (hk : k = 0) :
    eqToHom h ≫ w337720 d i k = 𝟙 (d.obj i) := by
  subst hk
  have h1 : w337720 d i 0 = 𝟙 (d.obj i) := rfl
  have h2 : eqToHom h = 𝟙 (d.obj i) := rfl
  rw [h1, h2]
  exact Category.id_comp (𝟙 (d.obj i))

private theorem w774496 (d : w389887 X) (i : ℕ) :
    w730377 d (le_refl i) = 𝟙 (d.obj i) :=
  w267776 d i (i - i)
    (congrArg d.obj (Nat.add_sub_cancel' (le_refl i)).symm) (Nat.sub_self i)

private theorem w934262 (d : w389887 X) (i : ℕ) :
    w337720 d i 0 = 𝟙 (d.obj i) := rfl

private theorem w904243 (d : w389887 X) (i k : ℕ) :
    w337720 d i (k + 1) = d.map (i + k) ≫ w337720 d i k := rfl

private theorem w757739 (d : w389887 X) {n m : ℕ} (h : n = m) :
    d.map n ≫ eqToHom (congrArg d.obj h) =
      eqToHom (show d.obj (n + 1) = d.obj (m + 1) by rw [h]) ≫ d.map m := by
  subst h
  simp

private theorem w583312 (d : w389887 X) (i : ℕ) {k k' : ℕ} (h : k = k') :
    w337720 d i k =
      eqToHom (show d.obj (i + k) = d.obj (i + k') by rw [h]) ≫ w337720 d i k' := by
  subst h
  simp

private theorem w329483 (d : w389887 X) {i i' : ℕ} (h : i = i') (k : ℕ) :
    w337720 d i k =
      eqToHom (show d.obj (i + k) = d.obj (i' + k) by rw [h]) ≫ w337720 d i' k ≫
        eqToHom (show d.obj i' = d.obj i by rw [h]) := by
  subst h
  simp

private theorem w248036 (d : w389887 X) (i a b : ℕ) :
    w337720 d (i + a) b ≫ w337720 d i a =
      eqToHom (congrArg d.obj (Nat.add_assoc i a b)) ≫ w337720 d i (a + b) := by
  induction b with
  | zero =>
      show w337720 d (i + a) 0 ≫ w337720 d i a
          = eqToHom (rfl : d.obj (i + a) = d.obj (i + a)) ≫ w337720 d i a
      rw [w934262, eqToHom_refl, Category.id_comp]
      exact Category.id_comp _
  | succ b ih =>
      rw [w904243, Category.assoc, ih, ← Category.assoc,
        w757739 d (Nat.add_assoc i a b), Category.assoc]
      rfl

private theorem w978637 (d : w389887 X) {i j : ℕ} (h : i ≤ j) (k : ℕ)
    (hk : j = i + k) :
    w730377 d h = eqToHom (congrArg d.obj hk) ≫ w337720 d i k := by
  subst hk
  unfold w730377
  rw [w583312 d i (show i + k - i = k by omega)]
  simp

private theorem w613997 (d : w389887 X) {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) :
    w730377 d hjl ≫ w730377 d hij = w730377 d (hij.trans hjl) := by
  rw [w978637 d hjl (l - j) (by omega), w978637 d hij (j - i) (by omega),
    w978637 d (hij.trans hjl) ((j - i) + (l - j)) (by omega),
    w329483 d (show j = i + (j - i) by omega) (l - j)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [w248036 d i (j - i) (l - j)]
  simp

def w719260 (d : w389887 X) : ℕᵒᵖ ⥤ Scheme.{u} where
  obj n := d.obj n.unop
  map f := w730377 d (leOfHom f.unop)
  map_id n := w774496 d n.unop
  map_comp f g := (w613997 d (leOfHom g.unop) (leOfHom f.unop)).symm

@[simp]
theorem w251462 (d : w389887 X) (i : ℕ) : d.w719260.obj (op i) = d.obj i := rfl

private theorem w660872 (d : w389887 X) (i : ℕ) :
    w337720 d i 1 = d.map i := by
  show d.map (i + 0) ≫ w337720 d i 0 = d.map i
  exact Category.comp_id _

private theorem w684534 (d : w389887 X) (i : ℕ) {k k' : ℕ} (h : k = k')
    (hobj : d.obj (i + k) = d.obj (i + k')) :
    eqToHom hobj ≫ w337720 d i k' = w337720 d i k := by
  subst h
  simp

private theorem w316232 (d : w389887 X) (i : ℕ) (h : i ≤ i + 1) :
    w730377 d h = d.map i := by
  have h1 : i + 1 - i = 1 := by omega
  have h2 := w684534 d i h1
    (show d.obj (i + (i + 1 - i)) = d.obj (i + 1) by rw [h1])
  unfold w730377
  rw [← h2, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  exact w660872 d i

@[simp]
theorem w343374 (d : w389887 X) (i : ℕ) :
    d.w719260.map (homOfLE (Nat.le_succ i)).op = d.map i :=
  w316232 d i (Nat.le_succ i)

theorem w515996 (d : w389887 X) (i : ℕ) (hi : i < d.length) :
    w718279 (d.w719260.map (homOfLE (Nat.le_succ i)).op) (d.center i) := by
  have h := d.w422292 i hi
  rw [w343374]
  exact h

def v751272 (d : w389887 X) : w129261 X where
  length := d.length
  w719260 := d.w719260
  isoZero := d.isoZero
  center := d.center
  w422292 := fun i hi => w515996 d i hi

@[simp]
theorem w390034 (d : w389887 X) : d.v751272.length = d.length := rfl

@[simp]
theorem w395019 (d : w389887 X) : d.v751272.w719260 = d.w719260 := rfl

theorem w482395 (d : w389887 X) (i : ℕ) : d.v751272.v482225 i = d.obj i := rfl

@[simp]
theorem w459070 (d : w389887 X) (i : ℕ) : d.v751272.center i = d.center i := rfl

@[simp]
theorem w635713 (d : w389887 X) : d.v751272.isoZero = d.isoZero := rfl

@[simp]
theorem w901122 (d : w389887 X) (i : ℕ) : d.v751272.w058096 i = d.map i :=
  w343374 d i

@[simp]
theorem w553969 (d : w389887 X) (i : ℕ) : d.v751272.w011900 i = proj d i := by
  induction i with
  | zero =>
      have h0 : d.v751272.v105279 (Nat.zero_le 0) = 𝟙 (d.v751272.v482225 0) :=
        d.v751272.w719260.map_id (op 0)
      have h1 : d.v751272.w011900 0 = d.v751272.v105279 (Nat.zero_le 0) ≫ d.v751272.isoZero.hom :=
        w129261.w521459 d.v751272 0
      have h2 : d.v751272.w011900 0 = d.v751272.isoZero.hom := by
        rw [h1, h0, Category.id_comp]
      exact h2
  | succ j ih =>
      have h2 : d.v751272.v105279 (Nat.le_succ j) = d.map j :=
        (w129261.w699918 d.v751272 (Nat.le_succ j)).trans (w343374 d j)
      have h3 : d.v751272.v105279 (Nat.le_succ j) ≫ d.v751272.w011900 j
          = d.v751272.w011900 (j + 1) :=
        w129261.w258410 d.v751272 (Nat.le_succ j)
      have h5 : d.v751272.v105279 (Nat.le_succ j) ≫ d.v751272.w011900 j
          = d.map j ≫ proj d j := by
        rw [h2, ih]
        exact rfl
      exact h3.symm.trans h5

def w572565 (s : w129261 X) : w389887 X where
  length := s.length
  obj := s.v482225
  map := s.w058096
  isoZero := s.isoZero
  center := s.center
  w422292 := fun i hi => s.w836267 i hi

@[simp]
theorem w196063 (s : w129261 X) : (w572565 s).length = s.length := rfl

@[simp]
theorem w311909 (s : w129261 X) (i : ℕ) : (w572565 s).obj i = s.v482225 i := rfl

@[simp]
theorem w488157 (s : w129261 X) (i : ℕ) : (w572565 s).map i = s.w058096 i := rfl

@[simp]
theorem w939963 (s : w129261 X) (i : ℕ) : (w572565 s).center i = s.center i := rfl

@[simp]
theorem w853430 (s : w129261 X) : (w572565 s).isoZero = s.isoZero := rfl

theorem w293577 (s : w129261 X) (i : ℕ) : proj (w572565 s) i = s.w011900 i := by
  induction i with
  | zero =>
    have h1 : s.w719260.map (homOfLE (le_refl (0 : ℕ))).op = 𝟙 (s.w719260.obj (Opposite.op 0)) :=
      s.w719260.map_id (Opposite.op 0)
    have h2 : s.w011900 0 = s.isoZero.hom := by
      rw [w129261.w521459, w129261.w699918, h1, Category.id_comp]
    exact h2.symm
  | succ i ih =>
    show (w572565 s).map i ≫ proj (w572565 s) i = s.w011900 (i + 1)
    rw [ih]
    show s.w058096 i ≫ s.w011900 i = s.w011900 (i + 1)
    rw [w129261.w576399, w129261.w258410]

end w389887

def w097827 (X : Scheme.{u}) : w389887 X where
  length := 0
  obj := fun _ => X
  map := fun _ => 𝟙 X
  isoZero := Iso.refl X
  center := fun _ => ⊤
  w422292 := fun i hi => absurd hi (Nat.not_lt_zero i)

@[simp]
theorem w479147 (X : Scheme.{u}) : (w097827 X).length = 0 := rfl

@[simp]
theorem w619526 (X : Scheme.{u}) (i : ℕ) : (w097827 X).obj i = X := rfl

@[simp]
theorem w521063 (X : Scheme.{u}) (i : ℕ) : (w097827 X).map i = 𝟙 X := rfl

@[simp]
theorem w022263 (X : Scheme.{u}) (i : ℕ) : (w097827 X).center i = ⊤ := rfl

@[simp]
theorem w123852 (X : Scheme.{u}) :
    (w097827 X).isoZero = Iso.refl X := rfl

structure w519411 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) extends w389887 X where
  proj : ∀ i : ℕ, tow389887.obj i ⟶ X
  proj_zero : proj 0 = tow389887.isoZero.hom
  w375097 : ∀ i : ℕ, proj (i + 1) = tow389887.map i ≫ proj i
  ideal : ∀ i : ℕ, (tow389887.obj i).IdealSheafData
  boundary : ∀ i : ℕ, List (tow389887.obj i).IdealSheafData
  w263128 : ideal 0 = I.comap tow389887.isoZero.hom
  boundary_zero : boundary 0 = E.map (fun D => D.comap tow389887.isoZero.hom)
  w425098 : ∀ i, i < tow389887.length →
    ((tow389887.center i).support : Set ↥(tow389887.obj i)) ⊆ w185976 (ideal i) m
  w402044 : ∀ i, i < tow389887.length →
    AlgebraicGeometry.Smooth ((tow389887.center i).subschemeι ≫ proj i ≫ p)
  w164846 : ∀ i, i < tow389887.length →
    w537593 (proj i ≫ p) (tow389887.center i) (boundary i)
  w723795 : ∀ i, i < tow389887.length →
    w642662 (tow389887.map i) (tow389887.center i) ^ m * ideal (i + 1) =
      (ideal i).comap (tow389887.map i)
  w014886 : ∀ i, i < tow389887.length →
    boundary (i + 1) =
      (boundary i).map (w138317 (tow389887.map i) (tow389887.center i)) ++
        [w642662 (tow389887.map i) (tow389887.center i)]

namespace w519411

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem v180796 (d : w519411 p I m E) (i : ℕ) :
    d.proj i = w389887.proj d.tow389887 i := by
  induction i with
  | zero =>
      rw [w389887.v161519]
      exact d.proj_zero
  | succ i ih =>
      rw [d.w375097 i, w389887.w375097, ih]

theorem w850957 (d : w519411 p I m E) (i : ℕ) :
    d.proj i = d.tow389887.v751272.w011900 i :=
  (d.v180796 i).trans (w389887.w553969 d.tow389887 i).symm

private theorem w685755 (d : w519411 p I m E) (i : ℕ)
    (hi : i < d.tow389887.length) :
    ((d.tow389887.center i).support : Set ↥(d.tow389887.obj i)) ⊆
      w185976 (d.ideal i) m :=
  d.w425098 i hi

private theorem w476906 (d : w519411 p I m E) (i : ℕ)
    (hi : i < d.tow389887.length) :
    AlgebraicGeometry.Smooth
      ((d.tow389887.center i).subschemeι ≫ d.tow389887.v751272.w011900 i ≫ p) := by
  have h := d.w402044 i hi
  rw [w850957 d i] at h
  exact h

private theorem w559968 (d : w519411 p I m E) (i : ℕ)
    (hi : i < d.tow389887.length) :
    w537593 (d.tow389887.v751272.w011900 i ≫ p) (d.tow389887.center i)
      (d.boundary i) := by
  have h := d.w164846 i hi
  rw [d.w850957 i] at h
  exact h

private theorem w768407 (d : w519411 p I m E) (i : ℕ)
    (hi : i < d.tow389887.length) :
    w642662 (d.tow389887.v751272.w058096 i)
          (show (d.tow389887.v751272.v482225 i).IdealSheafData from d.tow389887.center i) ^ m *
        (show (d.tow389887.v751272.v482225 (i + 1)).IdealSheafData from d.ideal (i + 1)) =
      (show (d.tow389887.v751272.v482225 i).IdealSheafData from d.ideal i).comap
        (d.tow389887.v751272.w058096 i) := by
  have key := d.w723795 i hi
  have h : d.tow389887.v751272.w058096 i = d.tow389887.map i :=
    w389887.w901122 d.tow389887 i
  rw [h]
  exact key

private theorem w656728 (d : w519411 p I m E) (i : ℕ)
    (hi : i < d.tow389887.length) :
    d.boundary (i + 1) =
      (d.boundary i).map
          (w138317 (d.tow389887.v751272.w058096 i) (d.tow389887.center i)) ++
        [w642662 (d.tow389887.v751272.w058096 i) (d.tow389887.center i)] := by
  have key := d.w014886 i hi
  have h : d.tow389887.v751272.w058096 i = d.tow389887.map i :=
    w389887.w901122 d.tow389887 i
  rw [h]
  exact key

def w134221 (d : w519411 p I m E) : w570236 p I m E where
  tow129261 := d.tow389887.v751272
  ideal := d.ideal
  boundary := d.boundary
  w263128 := d.w263128
  boundary_zero := d.boundary_zero
  w402044 := fun i hi => w476906 d i hi
  w164846 := fun i hi => w559968 d i hi
  w425098 := fun i hi => w685755 d i hi
  w723795 := fun i hi => w768407 d i hi
  w014886 := fun i hi => w656728 d i hi

@[simp]
theorem w083339 (d : w519411 p I m E) :
    d.w134221.tow129261 = d.tow389887.v751272 := rfl

@[simp]
theorem w610928 (d : w519411 p I m E) :
    d.w134221.tow129261.length = d.tow389887.length := rfl

theorem w967116 (d : w519411 p I m E) (i : ℕ) :
    d.w134221.tow129261.v482225 i = d.tow389887.obj i := rfl

@[simp]
theorem w510445 (d : w519411 p I m E) (i : ℕ) :
    d.w134221.ideal i = d.ideal i := rfl

@[simp]
theorem w059440 (d : w519411 p I m E) (i : ℕ) :
    d.w134221.boundary i = d.boundary i := rfl

@[simp]
theorem w502449 (d : w519411 p I m E) (i : ℕ) :
    d.w134221.tow129261.center i = d.tow389887.center i := rfl

theorem w717568 (d : w519411 p I m E) (i : ℕ) :
    d.w134221.tow129261.w058096 i = d.tow389887.map i :=
  w389887.w901122 d.tow389887 i

theorem w559401 (d : w519411 p I m E) (i : ℕ) :
    d.w134221.tow129261.w011900 i = d.proj i :=
  (w389887.w553969 d.tow389887 i).trans (d.v180796 i).symm

@[simp]
theorem w093766 (d : w519411 p I m E) (i : ℕ) :
    d.w134221.w468724 i = d.proj i ≫ p := by
  rw [w570236.w636240, w559401]
  rfl

@[simp]
theorem w709319 (d : w519411 p I m E) :
    d.w134221.w160347 = d.ideal d.tow389887.length := rfl

private theorem w437373 (s : w570236 p I m E) :
    s.tow129261.w011900 0 = (w389887.w572565 s.tow129261).isoZero.hom := by
  have h1 : s.tow129261.w719260.map (homOfLE (le_refl (0 : ℕ))).op
      = 𝟙 (s.tow129261.w719260.obj (Opposite.op 0)) :=
    s.tow129261.w719260.map_id (Opposite.op 0)
  show s.tow129261.w011900 0 = s.tow129261.isoZero.hom
  rw [w129261.w521459, w129261.w699918, h1, Category.id_comp]

private theorem w853337 (s : w570236 p I m E) (i : ℕ) :
    s.tow129261.w011900 (i + 1) =
      (w389887.w572565 s.tow129261).map i ≫ s.tow129261.w011900 i := by
  show s.tow129261.w011900 (i + 1)
      = s.tow129261.w058096 i ≫ s.tow129261.w011900 i
  rw [w129261.w576399, w129261.w258410]

def w673309 (s : w570236 p I m E) : w519411 p I m E where
  tow389887 := w389887.w572565 s.tow129261
  proj := fun i => s.tow129261.w011900 i
  proj_zero := w437373 s
  w375097 := fun i => w853337 s i
  ideal := s.ideal
  boundary := s.boundary
  w263128 := s.w263128
  boundary_zero := s.boundary_zero
  w425098 := fun i hi => s.w425098 i hi
  w402044 := fun i hi => s.w402044 i hi
  w164846 := fun i hi => s.w164846 i hi
  w723795 := fun i hi => s.w723795 i hi
  w014886 := fun i hi => s.w014886 i hi

@[simp]
theorem w544967 (s : w570236 p I m E) :
    (w673309 s).tow389887 = w389887.w572565 s.tow129261 := rfl

@[simp]
theorem w661809 (s : w570236 p I m E) :
    (w673309 s).tow389887.length = s.tow129261.length := rfl

@[simp]
theorem w983105 (s : w570236 p I m E) (i : ℕ) :
    (w673309 s).proj i = s.tow129261.w011900 i := rfl

@[simp]
theorem w984427 (s : w570236 p I m E) (i : ℕ) :
    (w673309 s).tow389887.map i = s.tow129261.w058096 i := rfl

@[simp]
theorem w908849 (s : w570236 p I m E) (i : ℕ) :
    (w673309 s).ideal i = s.ideal i := rfl

@[simp]
theorem w360368 (s : w570236 p I m E) (i : ℕ) :
    (w673309 s).boundary i = s.boundary i := rfl

@[simp]
theorem w683304 (s : w570236 p I m E) (i : ℕ) :
    (w673309 s).tow389887.center i = s.tow129261.center i := rfl

end w519411

def w819959 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) : w519411 p I m E where
  tow389887 := w097827 X
  proj := fun _ => 𝟙 X
  proj_zero := rfl
  w375097 := fun _ => (Category.id_comp _).symm
  ideal := fun _ => I
  boundary := fun _ => E
  w263128 := (Scheme.IdealSheafData.comap_id I).symm
  boundary_zero := by simp [Scheme.IdealSheafData.comap_id]
  w425098 := fun i hi => absurd hi (Nat.not_lt_zero i)
  w402044 := fun i hi => absurd hi (Nat.not_lt_zero i)
  w164846 := fun i hi => absurd hi (Nat.not_lt_zero i)
  w723795 := fun i hi => absurd hi (Nat.not_lt_zero i)
  w014886 := fun i hi => absurd hi (Nat.not_lt_zero i)

@[simp]
theorem w200154 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (w819959 p I m E).tow389887 = w097827 X := rfl

@[simp]
theorem w099519 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (w819959 p I m E).tow389887.length = 0 := rfl

@[simp]
theorem w718341 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (w819959 p I m E).tow389887.obj i = X := rfl

@[simp]
theorem w279136 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (w819959 p I m E).tow389887.center i = ⊤ := rfl

@[simp]
theorem w327065 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (w819959 p I m E).proj i = 𝟙 X := rfl

@[simp]
theorem w304653 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (w819959 p I m E).ideal i = I := rfl

@[simp]
theorem w376302 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (w819959 p I m E).boundary i = E := rfl

@[simp]
theorem w355629 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (w819959 p I m E).w134221.tow129261.length = 0 := rfl

end w947660
