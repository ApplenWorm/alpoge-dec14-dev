import Mathlib

section

universe u v

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

namespace w947660

def w700544 {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.affineOpens) (f : Γ(X, U.1)),
    x ∈ U.1 ∧ f ∈ nonZeroDivisors Γ(X, U.1) ∧ I.ideal U = Ideal.span {f}

def w718279 {X X' : Scheme.{u}} (π : X' ⟶ X) (I : X.IdealSheafData) : Prop :=
  w700544 (I.comap π) ∧
    ∀ (W : Scheme.{u}) (g : W ⟶ X), w700544 (I.comap g) →
      ∃! h : W ⟶ X', h ≫ π = g

structure w129261 (X : Scheme.{u}) : Type (u + 1) where
  length : ℕ
  w719260 : ℕᵒᵖ ⥤ Scheme.{u}
  isoZero : w719260.obj (op 0) ≅ X
  center : ∀ i : ℕ, (w719260.obj (op i)).IdealSheafData
  w422292 : ∀ i : ℕ, i < length →
    w718279 (w719260.map (homOfLE (Nat.le_succ i)).op) (center i)

namespace w129261

variable {X : Scheme.{u}}

abbrev v482225 (s : w129261 X) (i : ℕ) : Scheme.{u} := s.w719260.obj (op i)

def v105279 (s : w129261 X) {i i' : ℕ} (h : i ≤ i') : s.v482225 i' ⟶ s.v482225 i :=
  s.w719260.map (homOfLE h).op

def w058096 (s : w129261 X) (i : ℕ) : s.v482225 (i + 1) ⟶ s.v482225 i :=
  s.v105279 (Nat.le_succ i)

def w011900 (s : w129261 X) (i : ℕ) : s.v482225 i ⟶ X :=
  s.v105279 (Nat.zero_le i) ≫ s.isoZero.hom

abbrev top (s : w129261 X) : Scheme.{u} := s.v482225 s.length

def v387898 (s : w129261 X) : s.top ⟶ X := s.w011900 s.length

theorem w258410 (s : w129261 X) {i i' : ℕ} (h : i ≤ i') :
    s.v105279 h ≫ s.w011900 i = s.w011900 i' :=
  Eq.trans (Category.assoc (s.v105279 h) (s.v105279 (Nat.zero_le i)) s.isoZero.hom).symm
    (congrArg (fun g => g ≫ s.isoZero.hom)
      (show s.v105279 h ≫ s.v105279 (Nat.zero_le i) = s.v105279 (Nat.zero_le i') from
        (s.w719260.map_comp (homOfLE h).op (homOfLE (Nat.zero_le i)).op).symm))

def v890150 (s : w129261 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ} (h : i ≤ i') :
    pullback φ (s.w011900 i') ⟶ pullback φ (s.w011900 i) :=
  pullback.map φ (s.w011900 i') φ (s.w011900 i) (𝟙 X') (s.v105279 h) (𝟙 X)
    ((Category.comp_id φ).trans (Category.id_comp φ).symm)
    ((Category.comp_id (s.w011900 i')).trans (s.w258410 h).symm)

def w602982 (s : w129261 X) (S : Set X) : Prop :=
  ∀ i : ℕ, i < s.length → ∀ x ∈ (s.center i).support, (s.w011900 i).base x ∈ S

end w129261

def w541461 {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFinitePresentation f] :
    TopologicalSpace.Closeds X :=
  ⟨(f.smoothLocus : Set X)ᶜ, isClosed_compl_iff.mpr f.smoothLocus.isOpen⟩

def w186931 {X X' : Scheme.{u}} (f : X' ⟶ X) (S : TopologicalSpace.Closeds X) :
    X'.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨f.base ⁻¹' (S : Set X), IsClosed.preimage f.base.hom.continuous S.2⟩

def w013894 (R : Type v) [CommRing R] [IsLocalRing R] (n : ℕ)
    (x : Fin n → R) : Prop :=
  Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R ∧ (n : WithBot ℕ∞) = ringKrullDim R

def w628910 {Y : Scheme.{u}} (D : Y.IdealSheafData) : Prop :=
  ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y) ∧
    ∃ (U : Y.affineOpens) (hy : y ∈ U.1) (n : ℕ) (f : Fin n → Γ(Y, U.1)) (J : Finset (Fin n)),
      w013894 (Y.presheaf.stalk y) n
          (fun i => Y.presheaf.germ U.1 y hy (f i)) ∧
        D.ideal U = Ideal.span {∏ i ∈ J, f i}

def w543961 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : w129261 X') (s : w129261 X) :
    Prop :=
  ∃ (r : ℕ → ℕ)
    (e : ∀ i, i ≤ s'.length →
      @CategoryTheory.Iso Scheme.{u} _ (s'.v482225 i) (pullback φ (s.w011900 (r i)))),
    (∀ i, i < s'.length → r i < s.length) ∧
    (∀ i j, j ≤ s'.length → i < j → r i < r j) ∧
    r s'.length = s.length ∧
    (∀ i, i < s.length →
      ((∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.w011900 i))).support) ↔
        ∃ j, j < s'.length ∧ r j = i)) ∧
    (∀ i, ∀ hi : i ≤ s'.length,
      (e i hi).hom ≫ pullback.fst φ (s.w011900 (r i)) = s'.w011900 i) ∧
    (∀ i, ∀ hi : i < s'.length, ∀ hr : r i ≤ r (i + 1),
      s'.w058096 i ≫ (e i hi.le).hom = (e (i + 1) hi).hom ≫ s.v890150 φ hr) ∧
    (∀ i, ∀ hi : i < s'.length,
      s'.center i
        = (s.center (r i)).comap ((e i hi.le).hom ≫ pullback.snd φ (s.w011900 (r i))))

abbrev w130682 (k K : Type u) [Field k] [Field K] [Algebra k K] :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k K))

abbrev v288993 {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (K : Type u) [Field K] [Algebra k K] : Scheme.{u} :=
  pullback p (w130682 k K)

abbrev w485544 {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (K : Type u) [Field K] [Algebra k K] : v288993 p K ⟶ X :=
  pullback.fst p (w130682 k K)

abbrev w802283 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (K : Type u) [Field K] [Algebra k K] :
    v288993 p K ⟶ Spec (CommRingCat.of K) :=
  pullback.snd p (w130682 k K)

abbrev w748736 : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
    w129261 X

def w530566 (R : w748736.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
    AlgebraicGeometry.Smooth ((R k X f).v387898 ≫ f) ∧
    AlgebraicGeometry.IsProper (R k X f).v387898 ∧
    CategoryTheory.IsIso
      (AlgebraicGeometry.morphismRestrict (R k X f).v387898 f.smoothLocus) ∧
    Dense ((R k X f).v387898.base ⁻¹' (f.smoothLocus : Set X)) ∧
    (R k X f).w602982 ((w541461 f : TopologicalSpace.Closeds X) : Set X) ∧
    w628910 (w186931 (R k X f).v387898 (w541461 f))

def w953847 (R : w748736.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X' : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) (f' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType f] [AlgebraicGeometry.QuasiCompact f]
    [AlgebraicGeometry.IsReduced X]
    [AlgebraicGeometry.LocallyOfFiniteType f'] [AlgebraicGeometry.QuasiCompact f']
    [AlgebraicGeometry.IsReduced X']
    (φ : X' ⟶ X) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r φ],
    φ ≫ f = f' → w543961 φ (R k X' f') (R k X f)

def w857401 (R : w748736.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X]
    (K : Type u) [Field K] [CharZero K] [Algebra k K]
    [AlgebraicGeometry.IsReduced (v288993 f K)],
    w543961 (w485544 f K)
      (R K (v288993 f K) (w802283 f K)) (R k X f)

def w193201 : Prop :=
  ∃ R : w748736.{u},
    w530566 R ∧ w953847 R ∧ w857401 R

def w492660 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X),
      AlgebraicGeometry.Smooth (π ≫ f) ∧
      AlgebraicGeometry.IsProper π ∧
      CategoryTheory.IsIso (AlgebraicGeometry.morphismRestrict π f.smoothLocus) ∧
      Dense (π.base ⁻¹' (f.smoothLocus : Set X))

end w947660

end

end
