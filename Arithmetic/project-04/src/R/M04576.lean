import Mathlib
import R.M92452
import R.M94334
import R.M61719
import R.M98547
import R.M77542
import R.M19847
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

noncomputable section

namespace w947660

namespace w129261

variable {X : Scheme.{u}}

@[simp]
theorem w841421 (s : w129261 X) {i : ℕ} (h : i ≤ i) :
    s.v105279 h = 𝟙 (s.v482225 i) := by
  rw [s.w699918, show ((homOfLE h).op : op i ⟶ op i) = 𝟙 (op i) from rfl, s.w719260.map_id]

theorem w534998 (s : w129261 X) :
    s.isoZero.inv ≫ s.w011900 0 = 𝟙 X := by
  rw [s.w019596, s.isoZero.inv_hom_id]

theorem w554351 (s : w129261 X) :
    s.w011900 0 ≫ s.isoZero.inv = 𝟙 (s.v482225 0) := by
  rw [s.w019596, s.isoZero.hom_inv_id]

instance w182924 (s : w129261 X) : IsIso (s.w011900 0) := by
  rw [s.w019596]
  infer_instance

@[reassoc, simp]
theorem w238499 (s : w129261 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    s.v890150 φ h ≫ pullback.fst φ (s.w011900 i) = pullback.fst φ (s.w011900 i') :=
  s.v705613 φ h

@[reassoc, simp]
theorem w823853 (s : w129261 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    s.v890150 φ h ≫ pullback.snd φ (s.w011900 i) =
      pullback.snd φ (s.w011900 i') ≫ s.v105279 h :=
  s.v605790 φ h

private theorem w842837 (s : w129261 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    {a : ℕ} (h : a ≤ a) :
    s.v890150 φ h = 𝟙 (pullback φ (s.w011900 a)) := by
  refine pullback.hom_ext ?_ ?_
  · rw [s.v705613, Category.id_comp]
  · rw [s.v605790, s.w841421, Category.comp_id, Category.id_comp]

private theorem w936818 (s : w129261 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    {a b c : ℕ} (hba : b ≤ a) (hcb : c ≤ b) (hca : c ≤ a) :
    s.v890150 φ hca = s.v890150 φ hba ≫ s.v890150 φ hcb := by
  refine pullback.hom_ext ?_ ?_
  · rw [s.v705613, Category.assoc, s.v705613, s.v705613]
  · rw [s.v605790, Category.assoc, s.v605790, ← Category.assoc,
      s.v605790, Category.assoc, s.w579160]

def w157813 (s : w129261 X) {X' : Scheme.{u}} (φ : X' ⟶ X) : ℕᵒᵖ ⥤ Scheme.{u} where
  obj i := pullback φ (s.w011900 i.unop)
  map {_ _} f := s.v890150 φ (leOfHom f.unop)
  map_id i := w842837 s φ (leOfHom (𝟙 i).unop)
  map_comp {_ _ _} f g :=
    w936818 s φ (leOfHom f.unop) (leOfHom g.unop) (leOfHom (f ≫ g).unop)

@[simp]
theorem w729774 (s : w129261 X) {X' : Scheme.{u}} (φ : X' ⟶ X) (i : ℕ) :
    (s.w157813 φ).obj (op i) = pullback φ (s.w011900 i) := rfl

@[simp]
theorem w323534 (s : w129261 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ}
    (h : i ≤ i') :
    (s.w157813 φ).map (homOfLE h).op = s.v890150 φ h := rfl

theorem w097115 (s : w129261 X) {X' : Scheme.{u}} (φ : X' ⟶ X) :
    IsIso (pullback.fst φ (s.w011900 0)) := by
  have hcomm : (𝟙 X') ≫ φ = (φ ≫ inv (s.w011900 0)) ≫ s.w011900 0 := by
    simp
  refine ⟨pullback.lift (𝟙 X') (φ ≫ inv (s.w011900 0)) hcomm, ?_, ?_⟩
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp, ← Category.assoc,
        pullback.condition, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · rw [pullback.lift_fst]

instance w013883 (s : w129261 X) {X' : Scheme.{u}} (φ : X' ⟶ X) :
    IsIso (pullback.fst φ (s.w011900 0)) :=
  s.w097115 φ

def w767275 (s : w129261 X) {X' : Scheme.{u}} (φ : X' ⟶ X) :
    (s.w157813 φ).obj (op 0) ≅ X' :=
  @asIso Scheme.{u} _ _ _ (pullback.fst φ (s.w011900 0)) (s.w097115 φ)

@[simp]
theorem w112942 (s : w129261 X) {X' : Scheme.{u}} (φ : X' ⟶ X) :
    (s.w767275 φ).hom = pullback.fst φ (s.w011900 0) := rfl

theorem w549023 (s : w129261 X) {X' : Scheme.{u}} (φ : X' ⟶ X) (i : ℕ) :
    IsPullback (pullback.snd φ (s.w011900 (i + 1))) (s.v890150 φ (Nat.le_succ i))
      (s.w058096 i) (pullback.snd φ (s.w011900 i)) := by
  have t : IsPullback (pullback.snd φ (s.w011900 i)) (pullback.fst φ (s.w011900 i))
      (s.w011900 i) φ := (IsPullback.of_hasPullback φ (s.w011900 i)).flip
  have hfst : s.v890150 φ (Nat.le_succ i) ≫ pullback.fst φ (s.w011900 i)
      = pullback.fst φ (s.w011900 (i + 1)) := s.v705613 φ (Nat.le_succ i)
  have w173505 : s.w058096 i ≫ s.w011900 i = s.w011900 (i + 1) := by
    rw [s.w576399, s.w258410]
  have hsnd : pullback.snd φ (s.w011900 (i + 1)) ≫ s.w058096 i
      = s.v890150 φ (Nat.le_succ i) ≫ pullback.snd φ (s.w011900 i) := by
    rw [s.v605790, s.w576399]
  have sq : IsPullback (pullback.snd φ (s.w011900 (i + 1)))
      (s.v890150 φ (Nat.le_succ i) ≫ pullback.fst φ (s.w011900 i))
      (s.w058096 i ≫ s.w011900 i) φ := by
    rw [hfst, w173505]
    exact (IsPullback.of_hasPullback φ (s.w011900 (i + 1))).flip
  exact sq.of_bot hsnd t

private theorem w926786 (s : w129261 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (i : ℕ) (hi : i < s.length) :
    w718279 ((s.w157813 φ).map (homOfLE (Nat.le_succ i)).op)
      ((s.center i).comap (pullback.snd φ (s.w011900 i))) :=
  (s.w836267 i hi).w301308 (pullback.snd φ (s.w011900 i))
    (s.w549023 φ i)

def w254409 (s : w129261 X) {X' : Scheme.{u}} (φ : X' ⟶ X) [AlgebraicGeometry.Flat φ] :
    w129261 X' where
  length := s.length
  w719260 := s.w157813 φ
  isoZero := s.w767275 φ
  center i := (s.center i).comap (pullback.snd φ (s.w011900 i))
  w422292 i hi := w926786 s φ i hi

@[simp]
theorem w396106 (s : w129261 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] : (s.w254409 φ).length = s.length := rfl

@[simp]
theorem w795267 (s : w129261 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.w254409 φ).v482225 i = pullback φ (s.w011900 i) := rfl

@[simp]
theorem w196058 (s : w129261 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.w254409 φ).w058096 i = s.v890150 φ (Nat.le_succ i) := rfl

@[simp]
theorem w444666 (s : w129261 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] :
    (s.w254409 φ).isoZero.hom = pullback.fst φ (s.w011900 0) := rfl

@[simp]
theorem w417397 (s : w129261 X) {X' : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.w254409 φ).center i = (s.center i).comap (pullback.snd φ (s.w011900 i)) := rfl

end w129261

theorem w804897 {X X' : Scheme.{u}} (s : w129261 X) (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] : w095652 φ (s.w254409 φ) s := by
  refine ⟨rfl, fun i _ => pullback.snd φ (s.w011900 i), ?_, ?_, ?_⟩
  · show pullback.snd φ (s.w011900 0) ≫ s.isoZero.hom
      = pullback.fst φ (s.w011900 0) ≫ φ
    rw [← s.w019596, pullback.condition]
  · intro i _
    exact s.w549023 φ i
  · intro i _
    rfl

end w947660
