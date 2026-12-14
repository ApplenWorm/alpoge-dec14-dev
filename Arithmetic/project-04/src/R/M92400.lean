import Mathlib
import R.M92452
import R.M25534
import R.M61719
import R.M08729
import R.M51935
import R.M36733
import R.M51970
import R.M81682
import R.M34720
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

def w357951 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (j : Fin q) : MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k :=
  (w748374 k (ULift.{u, 0} (Fin M ⊕ Fin n))).symm (F j)

theorem w654498 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (j : Fin q) :
    w748374 k (ULift.{u, 0} (Fin M ⊕ Fin n)) (w357951 k M n q F j) = F j :=
  (w748374 k (ULift.{u, 0} (Fin M ⊕ Fin n))).apply_symm_apply (F j)

def w803494 (M n q : ℕ) (s : Fin q → Fin n) :
    ULift.{u, 0} (Fin M ⊕ Fin q) → ULift.{u, 0} (Fin M ⊕ Fin n) :=
  fun i =>
    ULift.up (Sum.elim (fun a : Fin M => Sum.inl a) (fun j : Fin q => Sum.inr (s j)) i.down)

theorem w154984 (M n q : ℕ) (s : Fin q → Fin n) (hs : Function.Injective s) :
    Function.Injective (w803494.{u} M n q s) := by
  rintro ⟨x⟩ ⟨y⟩ h
  have h' : Sum.elim (fun a : Fin M => Sum.inl a) (fun j : Fin q => Sum.inr (s j)) x
      = Sum.elim (fun a : Fin M => Sum.inl a) (fun j : Fin q => Sum.inr (s j)) y :=
    congrArg ULift.down h
  have hxy : x = y := by
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        have hab : a = b := by simpa using h'
        exact congrArg Sum.inl hab
      | inr j => simp at h'
    | inr i =>
      cases y with
      | inl b => simp at h'
      | inr j =>
        simp only [Sum.elim_inr, Sum.inr.injEq] at h'
        exact congrArg Sum.inr (hs h')
  exact congrArg ULift.up hxy

def w715026 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    Matrix (Fin q) (Fin q) (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k) :=
  Matrix.of fun i j =>
    (MvPolynomial.pderiv (ULift.up (Sum.inr (s i)) : ULift.{u, 0} (Fin M ⊕ Fin n)))
      (w357951 k M n q F j)

theorem w289326 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) (i j : Fin q) :
    w715026 k M n q F s i j =
      (MvPolynomial.pderiv (ULift.up (Sum.inr (s i)) : ULift.{u, 0} (Fin M ⊕ Fin n)))
        (w357951 k M n q F j) := rfl

def w340742 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤))) :
    ULift.{u, 0} (Fin M ⊕ Fin q) → MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k :=
  fun i =>
    Sum.elim
      (fun a : Fin M => MvPolynomial.X (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n)))
      (fun j : Fin q => w357951 k M n q F j) i.down

theorem w369023 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (a : Fin M) :
    w340742 k M n q F (ULift.up (Sum.inl a)) =
      MvPolynomial.X (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n)) := rfl

theorem w500402 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (j : Fin q) :
    w340742 k M n q F (ULift.up (Sum.inr j)) = w357951 k M n q F j := rfl

private theorem w742334 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    (w265411 (w340742 k M n q F) (w803494.{u} M n q s)).det =
      (w715026 k M n q F s).det := by
  have w974735 : ∀ x y : Fin M ⊕ Fin n,
      (ULift.up x : ULift.{u, 0} (Fin M ⊕ Fin n)) = ULift.up y → x = y :=
    fun _ _ h => congrArg ULift.down h
  have w822548 : ∀ i j : ULift.{u, 0} (Fin M ⊕ Fin n), i ≠ j →
      (MvPolynomial.pderiv i)
          (MvPolynomial.X j : MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k) = 0 := by
    intro i j h
    simp [MvPolynomial.pderiv_X, Ne.symm h]
  have key :
      (w265411 (w340742 k M n q F) (w803494.{u} M n q s)).submatrix
          ⇑(Equiv.ulift.symm : (Fin M ⊕ Fin q) ≃ ULift.{u, 0} (Fin M ⊕ Fin q))
          ⇑(Equiv.ulift.symm : (Fin M ⊕ Fin q) ≃ ULift.{u, 0} (Fin M ⊕ Fin q)) =
        Matrix.fromBlocks
          (1 : Matrix (Fin M) (Fin M) (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k))
          (Matrix.of fun (a : Fin M) (j : Fin q) =>
            (MvPolynomial.pderiv (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n)))
              (w357951 k M n q F j))
          0 (w715026 k M n q F s) := by
    apply Matrix.ext
    intro x y
    simp only [Matrix.submatrix_apply, w405834]
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        show (MvPolynomial.pderiv (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n)))
              (MvPolynomial.X (ULift.up (Sum.inl b) : ULift.{u, 0} (Fin M ⊕ Fin n))) =
            (1 : Matrix (Fin M) (Fin M) (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k)) a b
        by_cases h : a = b
        · subst h
          rw [MvPolynomial.pderiv_X_self, Matrix.one_apply_eq]
        · rw [Matrix.one_apply_ne h]
          exact w822548 _ _ fun hc => h (Sum.inl_injective (w974735 _ _ hc))
      | inr j => rfl
    | inr i =>
      cases y with
      | inl b =>
        show (MvPolynomial.pderiv (ULift.up (Sum.inr (s i)) : ULift.{u, 0} (Fin M ⊕ Fin n)))
              (MvPolynomial.X (ULift.up (Sum.inl b) : ULift.{u, 0} (Fin M ⊕ Fin n))) = 0
        refine w822548 _ _ ?_
        intro hc
        have hc' := w974735 _ _ hc
        simp at hc'
      | inr j => rfl
  have w557112 := Matrix.det_submatrix_equiv_self
      (Equiv.ulift.symm : (Fin M ⊕ Fin q) ≃ ULift.{u, 0} (Fin M ⊕ Fin q))
      (w265411 (w340742 k M n q F) (w803494.{u} M n q s))
  rw [key, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at w557112
  exact w557112.symm

theorem w847027 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    w687569 (w340742 k M n q F) (w803494.{u} M n q s) =
      w388396 (w340742 k M n q F) (w715026 k M n q F s).det := by
  have h := w742334 k M n q F s
  show w388396 (w340742 k M n q F)
      (w265411 (w340742 k M n q F) (w803494.{u} M n q s)).det =
    w388396 (w340742 k M n q F) (w715026 k M n q F s).det
  rw [h]

def w749591 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)) :=
  w748374 k (ULift.{u, 0} (Fin M ⊕ Fin n)) (w715026 k M n q F s).det

theorem w443939 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    w749591 k M n q F s =
      w748374 k (ULift.{u, 0} (Fin M ⊕ Fin n))
        ((w388396 (w340742 k M n q F)).symm
          (w687569 (w340742 k M n q F) (w803494.{u} M n q s))) := by
  have h := w847027 k M n q F s
  unfold w749591
  rw [h, AlgEquiv.symm_apply_apply]

def w913252 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    Spec (CommRingCat.of (w316060 (w340742 k M n q F) (w803494.{u} M n q s))) ⟶
      Spec (CommRingCat.of (w979005 (w340742 k M n q F))) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (w979005 (w340742 k M n q F))
      (w316060 (w340742 k M n q F) (w803494.{u} M n q s))))

theorem w769900 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    IsOpenImmersion (w913252 k M n q F s) := by
  unfold w913252
  infer_instance

instance w225132 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    IsOpenImmersion (w913252 k M n q F s) :=
  w769900 k M n q F s

def w862935 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    ((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (w749591 k M n q F s)).toScheme ⟶
      Spec (CommRingCat.of (w979005 (w340742 k M n q F))) :=
  ((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
      (w749591 k M n q F s)).ι ≫
    (w297362 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
      Spec.map (CommRingCat.ofHom
        ((w388396 (w340742 k M n q F)).symm.toRingEquiv.toRingHom))

private def w209829 {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Spec (CommRingCat.of B) ≅ Spec (CommRingCat.of A) :=
  Scheme.Spec.mapIso e.toCommRingCatIso.op

private theorem w564804 {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) : IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) := by
  refine ⟨(w209829 e).inv, ?_, ?_⟩
  · exact (w209829 e).hom_inv_id
  · exact (w209829 e).inv_hom_id

theorem w150418 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    IsOpenImmersion (w862935 k M n q F s) := by
  have : IsIso (Spec.map (CommRingCat.ofHom
      ((w388396 (w340742 k M n q F)).symm.toRingEquiv.toRingHom))) :=
    w564804 ((w388396 (w340742 k M n q F)).symm.toRingEquiv)
  unfold w862935
  infer_instance

instance w522517 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    IsOpenImmersion (w862935 k M n q F s) :=
  w150418 k M n q F s

private theorem w735613 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : ↥X) :
    ⇑(f ≫ g).base x = ⇑g.base (⇑f.base x) := rfl

private theorem w346522 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Set.range ⇑(f ≫ g).base = ⇑g.base '' Set.range ⇑f.base := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⇑f.base x, ⟨x, rfl⟩, (w735613 f g x).symm⟩
  · rintro ⟨y, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, w735613 f g x⟩

private theorem w674937 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (S : Set ↥X) :
    ⇑(f ≫ g).base '' S = ⇑g.base '' (⇑f.base '' S) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⇑f.base x, ⟨x, hx, rfl⟩, (w735613 f g x).symm⟩
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, w735613 f g x⟩

private theorem w268479 {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    ⇑e.hom.base '' ((e.hom ⁻¹ᵁ U : X.Opens) : Set ↥X) = (U : Set ↥Y) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    refine ⟨⇑e.inv.base y, ?_, Scheme.inv_hom_apply e y⟩
    show ⇑e.hom.base (⇑e.inv.base y) ∈ (U : Set ↥Y)
    rw [Scheme.inv_hom_apply e y]
    exact hy

private theorem w287813 {X Y : Scheme.{u}} (e : X ≅ Y) (U : X.Opens) :
    ⇑e.hom.base '' ((U : X.Opens) : Set ↥X) = ((e.inv ⁻¹ᵁ U : Y.Opens) : Set ↥Y) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    show ⇑e.inv.base (⇑e.hom.base x) ∈ ((U : X.Opens) : Set ↥X)
    rw [Scheme.hom_inv_apply e x]
    exact hx
  · intro hy
    exact ⟨⇑e.inv.base y, hy, Scheme.inv_hom_apply e y⟩

private theorem w698268 {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (a : A) :
    ⇑(Spec.map (CommRingCat.ofHom e.toRingHom)).base ''
        (PrimeSpectrum.basicOpen (e a) : Set (PrimeSpectrum B))
      = (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) := by
  have h2 : (PrimeSpectrum.basicOpen (e a) : Opens (PrimeSpectrum B))
      = (Spec (CommRingCat.of B)).basicOpen
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (e a)) := by
    have h2' : (Spec (CommRingCat.of B)).basicOpen
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (e a))
        = (PrimeSpectrum.basicOpen (e a) : Opens (PrimeSpectrum B)) :=
      basicOpen_eq_of_affine _
    exact h2'.symm
  have h3 : Spec.map (CommRingCat.ofHom e.symm.toRingHom) ⁻¹ᵁ
        ((Spec (CommRingCat.of B)).basicOpen
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (e a)))
      = (Spec (CommRingCat.of A)).basicOpen
          ((Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom e.symm.toRingHom)))
            ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (e a))) :=
    Scheme.preimage_basicOpen (Spec.map (CommRingCat.ofHom e.symm.toRingHom)) _
  have h4 : (Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom e.symm.toRingHom)))
        ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (e a))
      = (Scheme.ΓSpecIso (CommRingCat.of A)).inv ((e.symm.toRingHom) (e a)) :=
    (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom e.symm.toRingHom))) (e a)).symm
  have h5 : (e.symm.toRingHom) (e a) = a := by simp
  have w911673 : (Spec (CommRingCat.of A)).basicOpen
               ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)
      = (PrimeSpectrum.basicOpen a : Opens (PrimeSpectrum A)) :=
    basicOpen_eq_of_affine _
  have w825371 : (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ⁻¹ᵁ
        (PrimeSpectrum.basicOpen (e a) : Opens (PrimeSpectrum B)))
      = (PrimeSpectrum.basicOpen a : Opens (PrimeSpectrum A)) := by
    rw [h2, h3, h4, h5]
    exact w911673
  have h1 : ⇑(Spec.map (CommRingCat.ofHom e.toRingHom)).base ''
        (PrimeSpectrum.basicOpen (e a) : Set (PrimeSpectrum B))
      = ((Spec.map (CommRingCat.ofHom e.symm.toRingHom) ⁻¹ᵁ
          (PrimeSpectrum.basicOpen (e a) : Opens (PrimeSpectrum B))) :
          Set ↥(Spec (CommRingCat.of A))) :=
    w287813 (w209829 e) (PrimeSpectrum.basicOpen (e a))
  exact h1.trans (congrArg (fun U : (Spec (CommRingCat.of A)).Opens =>
    (U : Set ↥(Spec (CommRingCat.of A)))) w825371)

theorem w917989 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    Set.range ⇑(w913252 k M n q F s).base =
      Set.range ⇑(w862935 k M n q F s).base := by
  have hL : Set.range ⇑(w913252 k M n q F s).base =
      (PrimeSpectrum.basicOpen
          (w687569 (w340742 k M n q F) (w803494.{u} M n q s)) :
        Set (PrimeSpectrum (w979005 (w340742 k M n q F)))) :=
    w906485 (w340742 k M n q F) (w803494.{u} M n q s)
  have hR1 : Set.range ⇑(w862935 k M n q F s).base
      = ⇑((w297362 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
            Spec.map (CommRingCat.ofHom
              ((w388396 (w340742 k M n q F)).symm.toRingEquiv.toRingHom))).base ''
          Set.range ⇑(((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (w749591 k M n q F s)).ι).base :=
    w346522
      (((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (w749591 k M n q F s)).ι)
      ((w297362 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
        Spec.map (CommRingCat.ofHom
          ((w388396 (w340742 k M n q F)).symm.toRingEquiv.toRingHom)))
  have hD : Set.range ⇑(((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (w749591 k M n q F s)).ι).base
      = (((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (w749591 k M n q F s) :
          (w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
          Set ↥(w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n)))) :=
    Scheme.Opens.range_ι _
  have w267316 : (w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (w749591 k M n q F s)
      = (w297362 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ⁻¹ᵁ
          (PrimeSpectrum.basicOpen (w715026 k M n q F s).det) :=
    w787385 k (ULift.{u, 0} (Fin M ⊕ Fin n))
      (w715026 k M n q F s).det
  have w652704 : ⇑(w297362 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom.base ''
        (((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (w749591 k M n q F s) :
          (w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
          Set ↥(w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))))
      = (PrimeSpectrum.basicOpen (w715026 k M n q F s).det :
          Set (PrimeSpectrum (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k))) := by
    rw [w267316]
    exact w268479 (w297362 k (ULift.{u, 0} (Fin M ⊕ Fin n)))
      (PrimeSpectrum.basicOpen (w715026 k M n q F s).det)
  have w557112 : (w715026 k M n q F s).det
      = ((w388396 (w340742 k M n q F)).symm.toRingEquiv)
          (w687569 (w340742 k M n q F) (w803494.{u} M n q s)) := by
    rw [w847027]
    simp
  have w983010 : ⇑(Spec.map (CommRingCat.ofHom
        ((w388396 (w340742 k M n q F)).symm.toRingEquiv.toRingHom))).base ''
        (PrimeSpectrum.basicOpen (w715026 k M n q F s).det :
          Set (PrimeSpectrum (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k)))
      = (PrimeSpectrum.basicOpen
            (w687569 (w340742 k M n q F) (w803494.{u} M n q s)) :
          Set (PrimeSpectrum (w979005 (w340742 k M n q F)))) := by
    rw [w557112]
    exact w698268 ((w388396 (w340742 k M n q F)).symm.toRingEquiv)
      (w687569 (w340742 k M n q F) (w803494.{u} M n q s))
  have w686150 : Set.range ⇑(w862935 k M n q F s).base
      = (PrimeSpectrum.basicOpen
            (w687569 (w340742 k M n q F) (w803494.{u} M n q s)) :
          Set (PrimeSpectrum (w979005 (w340742 k M n q F)))) := by
    rw [hR1, hD, w674937, w652704]
    exact w983010
  exact hL.trans w686150.symm

def w109597 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    Spec (CommRingCat.of (w316060 (w340742 k M n q F) (w803494.{u} M n q s))) ≅
      ((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (w749591 k M n q F s)).toScheme :=
  IsOpenImmersion.isoOfRangeEq (w913252 k M n q F s) (w862935 k M n q F s)
    (w917989 k M n q F s)

theorem w330888 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    (w109597 k M n q F s).inv ≫ w913252 k M n q F s =
      w862935 k M n q F s := by
  exact IsOpenImmersion.isoOfRangeEq_inv_fac (w913252 k M n q F s)
    (w862935 k M n q F s) (w917989 k M n q F s)

def w739162 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    Spec (CommRingCat.of (w316060 (w340742 k M n q F) (w803494.{u} M n q s))) ⟶
      Spec (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
      (w316060 (w340742 k M n q F) (w803494.{u} M n q s))))

private theorem w673885 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (i : ULift.{u, 0} (Fin M ⊕ Fin q)) :
    (((w388396 (w340742 k M n q F)).symm.toRingEquiv.toRingHom).comp
        (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
          (w979005 (w340742 k M n q F)))) (MvPolynomial.X i)
      = w340742 k M n q F i := by
  simp [w711258]

private theorem w489526 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤))) :
    ((((w388396 (w340742 k M n q F)).symm.toRingEquiv.toRingHom).comp
        (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
          (w979005 (w340742 k M n q F)))).comp
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k))
      = (MvPolynomial.C : k →+* MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k) := by
  ext c
  simp [w711258, MvPolynomial.algebraMap_eq]

private theorem w164807 {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z)
    (x : ↑(Z.presheaf.obj (Opposite.op ⊤))) :
    (Scheme.Hom.appTop (a ≫ b)) x
      = (Scheme.Hom.appTop a) ((Scheme.Hom.appTop b) x) := rfl

theorem w131600 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) :
    w278268 k M n q F
        ((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
          (w749591 k M n q F s)) =
      (w109597 k M n q F s).inv ≫ w739162 k M n q F s ≫
        (w297362 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv := by
  have w783857 : w862935 k M n q F s =
      ((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
          (w749591 k M n q F s)).ι ≫
        (w297362 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
          Spec.map (CommRingCat.ofHom
            ((w388396 (w340742 k M n q F)).symm.toRingEquiv.toRingHom)) := rfl
  have h1 : w739162 k M n q F s =
      w913252 k M n q F s ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
            (w979005 (w340742 k M n q F)))) :=
    w485441 (w340742 k M n q F) (w803494.{u} M n q s)
  have w795422 : ∀ {Z : Scheme.{u}}
      (g : Spec (CommRingCat.of (w979005 (w340742 k M n q F))) ⟶ Z),
      (w109597 k M n q F s).inv ≫ w913252 k M n q F s ≫ g
        = w862935 k M n q F s ≫ g := by
    intro Z g
    rw [← Category.assoc, w330888]
  have key : (w109597 k M n q F s).inv ≫ w739162 k M n q F s ≫
        (w297362 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv
      = ((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (w749591 k M n q F s)).ι ≫
          (w297362 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
            Spec.map (CommRingCat.ofHom
              (((w388396 (w340742 k M n q F)).symm.toRingEquiv.toRingHom).comp
                (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
                  (w979005 (w340742 k M n q F))))) ≫
              (w297362 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv := by
    rw [h1, Category.assoc, w795422, w783857, CommRingCat.ofHom_comp, Spec.map_comp]
    simp only [Category.assoc]
  have hτ : (w297362 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv ≫
      w643991 k (ULift.{u, 0} (Fin M ⊕ Fin q))
      = Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)) := by
    simp
  have hσ : (w297362 k (ULift.{u, 0} (Fin M ⊕ Fin n))).inv ≫
      w643991 k (ULift.{u, 0} (Fin M ⊕ Fin n))
      = Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k)) := by
    simp
  have hA : (((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (w749591 k M n q F s)).ι ≫
          (w297362 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
            Spec.map (CommRingCat.ofHom
              (((w388396 (w340742 k M n q F)).symm.toRingEquiv.toRingHom).comp
                (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
                  (w979005 (w340742 k M n q F))))) ≫
              (w297362 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv) ≫
        w643991 k (ULift.{u, 0} (Fin M ⊕ Fin q))
      = ((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (w749591 k M n q F s)).ι ≫
          w643991 k (ULift.{u, 0} (Fin M ⊕ Fin n)) := by
    simp only [Category.assoc]
    rw [hτ, ← Spec.map_comp, ← CommRingCat.ofHom_comp, w489526 k M n q F, ← hσ,
      Iso.hom_inv_id_assoc]
  have hB : ∀ i : ULift.{u, 0} (Fin M ⊕ Fin q),
      (Scheme.Hom.appTop (w278268 k M n q F
          ((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (w749591 k M n q F s))))
        (AffineSpace.coord (Spec (CommRingCat.of k)) i)
      = (Scheme.Hom.appTop (((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
            (w749591 k M n q F s)).ι ≫
          (w297362 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom ≫
            Spec.map (CommRingCat.ofHom
              (((w388396 (w340742 k M n q F)).symm.toRingEquiv.toRingHom).comp
                (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
                  (w979005 (w340742 k M n q F))))) ≫
              (w297362 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) := by
    intro i
    have e1 : (Scheme.Hom.appTop (w297362 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv)
          (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k))).inv
            (MvPolynomial.X i) := by
      have h : (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k))).hom
          ((Scheme.Hom.appTop (w297362 k (ULift.{u, 0} (Fin M ⊕ Fin q))).inv)
            (AffineSpace.coord (Spec (CommRingCat.of k)) i))
          = MvPolynomial.X i :=
        (w976511 k (ULift.{u, 0} (Fin M ⊕ Fin q))
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)).symm.trans
          (w377476 k (ULift.{u, 0} (Fin M ⊕ Fin q)) i)
      rw [← h, Iso.hom_inv_id_apply]
    have e2 : (Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom
          (((w388396 (w340742 k M n q F)).symm.toRingEquiv.toRingHom).comp
            (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
              (w979005 (w340742 k M n q F)))))))
          ((Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k))).inv
            (MvPolynomial.X i))
        = (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k))).inv
            (w340742 k M n q F i) := by
      rw [← w673885 k M n q F i]
      exact (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
          (((w388396 (w340742 k M n q F)).symm.toRingEquiv.toRingHom).comp
            (algebraMap (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin q)) k)
              (w979005 (w340742 k M n q F)))))))
        (MvPolynomial.X i)).symm
    have w694113 : (Scheme.Hom.appTop (w297362 k (ULift.{u, 0} (Fin M ⊕ Fin n))).hom)
          ((Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin M ⊕ Fin n)) k))).inv
            (w340742 k M n q F i))
        = w748374 k (ULift.{u, 0} (Fin M ⊕ Fin n)) (w340742 k M n q F i) :=
      (w928974 k (ULift.{u, 0} (Fin M ⊕ Fin n)) (w340742 k M n q F i)).symm
    rw [w164807, w164807, w164807, e1, e2, w694113]
    obtain ⟨i⟩ := i
    cases i with
    | inl a =>
      rw [w369023, w697926]
      exact w538367 k M n q F _ a
    | inr j =>
      rw [w500402, w654498]
      exact w638189 k M n q F _ j
  rw [key]
  apply AffineSpace.hom_ext
  · exact (w869217 k M n q F _).trans hA.symm
  · exact hB

theorem w758124 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (s : Fin q → Fin n) (hs : Function.Injective s) :
    Smooth (w278268 k M n q F
      ((w776099 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen
        (w749591 k M n q F s))) := by
  have w387345 : Smooth (w739162 k M n q F s) :=
    w350359 (w340742 k M n q F) (w803494.{u} M n q s)
      (w154984 M n q s hs)
  rw [w131600 k M n q F s]
  infer_instance

end w947660

end
