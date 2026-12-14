import Mathlib
import R.M92452
import R.M25534
import R.M61719
import R.M08729
import R.M97060
import R.M93428
import R.M88821
import R.M21731
import R.M39239
import R.M40628
import R.M16510
import R.M31313
import R.M95276
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

theorem w461469 {X : Scheme.{u}} [IrreducibleSpace ↥X]
    (I : X.IdealSheafData) (h : (↑I.support : Set ↥X) ≠ Set.univ) :
    w378854 I := by
  intro T hT hsub
  have huniv : IsIrreducible (Set.univ : Set ↥X) := IrreducibleSpace.isIrreducible_univ ↥X
  have hle : (Set.univ : Set ↥X) ⊆ T := hT.2 huniv (Set.subset_univ T)
  exact h (Set.univ_subset_iff.mp (hle.trans hsub))

private theorem w786008 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] : Function.Injective ⇑f.base :=
  (Scheme.Hom.isClosedEmbedding f).injective

private theorem w681317 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] : IsClosed (Set.range ⇑f.base) :=
  (Scheme.Hom.isClosedEmbedding f).isClosed_range

private theorem w739458 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] :
    ((Scheme.Hom.ker f).support : Set ↥Y) = Set.range ⇑f.base := by
  have w005232 := (w681317 f).closure_eq
  simp [Scheme.Hom.support_ker, w005232]

theorem w248262 {Y A A' : Scheme.{u}} (j : Y ⟶ A) (i : A ⟶ A')
    [IsClosedImmersion j] [IsClosedImmersion i] [IrreducibleSpace ↥A']
    (h : w378854 (Scheme.Hom.ker j)) :
    w378854 (Scheme.Hom.ker (j ≫ i)) := by
  refine w461469 _ ?_
  rw [w739458 (j ≫ i)]
  intro hrange
  have hsurj : ∀ z : ↥A', ∃ y : ↥Y, (j ≫ i).base y = z := by
    intro z
    have hz : z ∈ Set.range ⇑(j ≫ i).base := by
      rw [hrange]
      exact Set.mem_univ z
    exact Set.mem_range.mp hz
  obtain ⟨a'⟩ : Nonempty ↥A' := inferInstance
  obtain ⟨y, -⟩ := hsurj a'
  have w196179 : ∀ b : ↥A, ∃ y' : ↥Y, j.base y' = b := by
    intro b
    obtain ⟨y', hy'⟩ := hsurj (i.base b)
    refine ⟨y', w786008 i ?_⟩
    simpa using hy'
  refine h (irreducibleComponent (j.base y))
    (irreducibleComponent_mem_irreducibleComponents _) ?_
  rw [w739458 j]
  intro b _
  exact Set.mem_range.mpr (w196179 b)

private theorem w164807 {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z)
    (x : ↑(Z.presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (a ≫ b))) x
      = (ConcreteCategory.hom (Scheme.Hom.appTop a))
          ((ConcreteCategory.hom (Scheme.Hom.appTop b)) x) := by
  have h : Scheme.Hom.appTop (a ≫ b) = Scheme.Hom.appTop b ≫ Scheme.Hom.appTop a := by
    simp
  rw [h]
  rfl

theorem w472332 {R : CommRingCat.{u}} {N M : Type u}
    (f : AffineSpace N (Spec R) ⟶ AffineSpace M (Spec R))
    (w257393 : f ≫ (AffineSpace M (Spec R) ↘ Spec R) = (AffineSpace N (Spec R) ↘ Spec R))
    (w721131 : ∀ i : N, ∃ s : ↑((AffineSpace M (Spec R)).presheaf.obj (Opposite.op ⊤)),
      (ConcreteCategory.hom (Scheme.Hom.appTop f)) s = AffineSpace.coord (Spec R) i) :
    IsClosedImmersion f := by
  choose s hs using w721131
  have w361636 : ∀ i : N,
      (ConcreteCategory.hom (Scheme.Hom.appTop
        (AffineSpace.homOfVector (AffineSpace M (Spec R) ↘ Spec R) s)))
        (AffineSpace.coord (Spec R) i) = s i := by
    intro i
    simp [AffineSpace.homOfVector_appTop_coord]
  have key : f ≫ AffineSpace.homOfVector (AffineSpace M (Spec R) ↘ Spec R) s
      = 𝟙 (AffineSpace N (Spec R)) := by
    apply AffineSpace.hom_ext
    · simp [w257393]
    · intro i
      rw [w164807, w361636 i, hs i]
      simp
  have hsurj : Function.Surjective (ConcreteCategory.hom (Scheme.Hom.appTop f)) := by
    intro x
    refine ⟨(ConcreteCategory.hom (Scheme.Hom.appTop
      (AffineSpace.homOfVector (AffineSpace M (Spec R) ↘ Spec R) s))) x, ?_⟩
    have h : (ConcreteCategory.hom (Scheme.Hom.appTop
          (f ≫ AffineSpace.homOfVector (AffineSpace M (Spec R) ↘ Spec R) s))) x
        = (ConcreteCategory.hom (Scheme.Hom.appTop (𝟙 (AffineSpace N (Spec R))))) x := by
      rw [key]
    rw [w164807] at h
    simpa using h
  exact IsClosedImmersion.of_surjective_of_isAffine f hsurj

def w918657 (k : Type u) [Field k] (n m : ℕ) :
    w776099 k (ULift.{u, 0} (Fin n)) ⟶ w776099 k (ULift.{u, 0} (Fin n ⊕ Fin m)) :=
  AffineSpace.homOfVector (w643991 k (ULift.{u, 0} (Fin n)))
    (w344130 n m (𝟙 (w776099 k (ULift.{u, 0} (Fin n)))))

def w288343 (k : Type u) [Field k] (n m : ℕ) :
    w776099 k (ULift.{u, 0} (Fin m)) ⟶ w776099 k (ULift.{u, 0} (Fin n ⊕ Fin m)) :=
  AffineSpace.homOfVector (w643991 k (ULift.{u, 0} (Fin m)))
    (w007219 n m (𝟙 (w776099 k (ULift.{u, 0} (Fin m)))))

@[simp]
theorem w167544 (k : Type u) [Field k] (n m : ℕ) :
    w918657 k n m ≫ w643991 k (ULift.{u, 0} (Fin n ⊕ Fin m)) =
      w643991 k (ULift.{u, 0} (Fin n)) := by
  simp [w918657]

@[simp]
theorem w565641 (k : Type u) [Field k] (n m : ℕ) :
    w288343 k n m ≫ w643991 k (ULift.{u, 0} (Fin n ⊕ Fin m)) =
      w643991 k (ULift.{u, 0} (Fin m)) := by
  simp [w288343]

private theorem w052692 {k : Type u} [Field k] {N : Type u} (j : N) :
    w317148 (𝟙 (w776099 k N)) j
      = AffineSpace.coord (Spec (CommRingCat.of k)) j := by
  simp

theorem w278865 (k : Type u) [Field k] (n m : ℕ)
    (i : ULift.{u, 0} (Fin n ⊕ Fin m)) :
    w317148 (w918657 k n m) i =
      Sum.elim (fun a : Fin n =>
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a))
        (fun _ : Fin m => 0) i.down := by
  have h : w317148 (w918657 k n m) i
      = w344130 n m (𝟙 (w776099 k (ULift.{u, 0} (Fin n)))) i := by
    simp only [w817222, w918657, AffineSpace.homOfVector_appTop_coord]
  rw [h]
  obtain ⟨j⟩ := i
  cases j with
  | inl a =>
      show w317148 (𝟙 (w776099 k (ULift.{u, 0} (Fin n)))) (ULift.up.{u, 0} a)
          = AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a)
      exact w052692 _
  | inr _ => rfl

theorem w819400 (k : Type u) [Field k] (n m : ℕ) (a : Fin n) :
    w317148 (w918657 k n m) (ULift.up.{u, 0} (Sum.inl a)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a) :=
  w278865 k n m (ULift.up.{u, 0} (Sum.inl a))

theorem w930754 (k : Type u) [Field k] (n m : ℕ) (b : Fin m) :
    w317148 (w918657 k n m) (ULift.up.{u, 0} (Sum.inr b)) = 0 :=
  w278865 k n m (ULift.up.{u, 0} (Sum.inr b))

theorem w378815 (k : Type u) [Field k] (n m : ℕ)
    (i : ULift.{u, 0} (Fin n ⊕ Fin m)) :
    w317148 (w288343 k n m) i =
      Sum.elim (fun _ : Fin n => 0)
        (fun b : Fin m =>
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b)) i.down := by
  have h : w317148 (w288343 k n m) i
      = w007219 n m (𝟙 (w776099 k (ULift.{u, 0} (Fin m)))) i := by
    simp only [w817222, w288343, AffineSpace.homOfVector_appTop_coord]
  rw [h]
  obtain ⟨j⟩ := i
  cases j with
  | inl _ => rfl
  | inr b =>
      show w317148 (𝟙 (w776099 k (ULift.{u, 0} (Fin m)))) (ULift.up.{u, 0} b)
          = AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b)
      exact w052692 _

theorem w327528 (k : Type u) [Field k] (n m : ℕ) (a : Fin n) :
    w317148 (w288343 k n m) (ULift.up.{u, 0} (Sum.inl a)) = 0 :=
  w378815 k n m (ULift.up.{u, 0} (Sum.inl a))

theorem w957115 (k : Type u) [Field k] (n m : ℕ) (b : Fin m) :
    w317148 (w288343 k n m) (ULift.up.{u, 0} (Sum.inr b)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b) :=
  w378815 k n m (ULift.up.{u, 0} (Sum.inr b))

theorem w336930 (k : Type u) [Field k] (n m : ℕ) :
    IsClosedImmersion (w918657 k n m) := by
  refine w472332 (w918657 k n m)
    (w167544 k n m) ?_
  rintro ⟨a⟩
  refine ⟨AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} (Sum.inl a)), ?_⟩
  have h : w317148 (w918657 k n m) (ULift.up.{u, 0} (Sum.inl a))
      = AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a) :=
    w819400 k n m a
  exact h

theorem w655030 (k : Type u) [Field k] (n m : ℕ) :
    IsClosedImmersion (w288343 k n m) := by
  refine w472332 (R := CommRingCat.of k)
    (N := ULift.{u, 0} (Fin m)) (M := ULift.{u, 0} (Fin n ⊕ Fin m))
    (w288343 k n m) (w565641 k n m) ?_
  intro i
  refine ⟨AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} (Sum.inr i.down)), ?_⟩
  exact w378815 k n m (ULift.up.{u, 0} (Sum.inr i.down))

instance w593436 (k : Type u) [Field k] (n m : ℕ) :
    IsClosedImmersion (w918657 k n m) :=
  w336930 k n m

instance w284091 (k : Type u) [Field k] (n m : ℕ) :
    IsClosedImmersion (w288343 k n m) :=
  w655030 k n m

theorem w692535 {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (q : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ w776099 k (ULift.{u, 0} (Fin n)))
    (hf : f ≫ w643991 k (ULift.{u, 0} (Fin n)) = q) :
    f ≫ w918657 k n m = AffineSpace.homOfVector q (w344130 n m f) := by
  apply AffineSpace.hom_ext
  · simp [hf]
  · intro i
    obtain ⟨j⟩ := i
    rw [w164807, AffineSpace.homOfVector_appTop_coord, ← w817222,
      w278865]
    cases j with
    | inl _ => rfl
    | inr _ => exact map_zero _

theorem w614700 {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (q : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ w776099 k (ULift.{u, 0} (Fin m)))
    (hf : f ≫ w643991 k (ULift.{u, 0} (Fin m)) = q) :
    f ≫ w288343 k n m = AffineSpace.homOfVector q (w007219 n m f) := by
  apply AffineSpace.hom_ext
  · simp [hf]
  · rintro ⟨j⟩
    rw [w164807, AffineSpace.homOfVector_appTop_coord]
    cases j with
    | inl a =>
        have h := w327528 k n m a
        rw [w817222] at h
        rw [h, map_zero, w989846]
    | inr b =>
        have h := w957115 k n m b
        rw [w817222] at h
        rw [h, w947276, w817222]

theorem w095652.v011996 {X : Scheme.{u}} (s : w129261 X) :
    w095652 (𝟙 X) s s := by
  refine ⟨rfl, fun i _ => 𝟙 (s.v482225 i), by simp, fun i _ => ?_, fun i _ => ?_⟩
  · exact IsPullback.of_id_fst
  · simp

theorem w690080 {X : Scheme.{u}} (s t : w129261 X)
    (h : w543961 (𝟙 X) s t) (hc : ∀ i : ℕ, i < t.length → t.center i ≠ ⊤) :
    s.v472058 t := by
  have : AlgebraicGeometry.Surjective (𝟙 X) := inferInstance
  exact w095652.v633342 (h.w690804 hc)
    (w095652.v011996 t)

private theorem w443120 (w387345 : w650846.{u}) (k : Type u)
    [Field k] (n : ℕ) :
    AlgebraicGeometry.Smooth (w643991 k (ULift.{u, 0} (Fin n))) :=
  w387345 k n

private theorem w904011 (w387345 : w650846.{u}) (k : Type u)
    [Field k] (n : ℕ) :
    w059955 (w643991 k (ULift.{u, 0} (Fin n))) [] := by
  have : AlgebraicGeometry.Smooth (w643991 k (ULift.{u, 0} (Fin n))) := w387345 k n
  exact w215506 (w643991 k (ULift.{u, 0} (Fin n)))

def w716446.w373765 (w387345 : w650846.{u}) {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)} (n : ℕ)
    (e : Y ⟶ w776099 k (ULift.{u, 0} (Fin n))) [IsClosedImmersion e]
    (w441061 : w378854 (Scheme.Hom.ker e))
    (hcomp : e ≫ w643991 k (ULift.{u, 0} (Fin n)) = p) :
    w716446 k Y p where
  w210473 := w776099 k (ULift.{u, 0} (Fin n))
  w398194 := w643991 k (ULift.{u, 0} (Fin n))
  emb := e
  w517248 := by unfold w776099; infer_instance
  w351380 := w443120 w387345 k n
  w480141 := by unfold w643991; infer_instance
  w874195 := by unfold w643991; infer_instance
  w137800 := inferInstance
  w607529 := w441061
  comp_eq := hcomp
  w113245 := w904011 w387345 k n

@[simp]
theorem w716446.w725538 (w387345 : w650846.{u}) {k : Type u} [Field k]
    [CharZero k] {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)} (n : ℕ)
    (e : Y ⟶ w776099 k (ULift.{u, 0} (Fin n))) [IsClosedImmersion e]
    (w441061 : w378854 (Scheme.Hom.ker e))
    (hcomp : e ≫ w643991 k (ULift.{u, 0} (Fin n)) = p) :
    (w716446.w373765 w387345 n e w441061 hcomp).w210473 =
      w776099 k (ULift.{u, 0} (Fin n)) :=
  rfl

end w947660

end
