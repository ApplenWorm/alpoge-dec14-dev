import P.M71681
import P.M02850

noncomputable section
namespace w439130.w611278.w732448
open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField w681870

abbrev spec (k R : Type) [CommRing k] [CommRing R] [Algebra k R] : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))

def w756521 {k R S : Type} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] (ψ : R →ₐ[k] S) :
    spec k S ⟶ spec k R := Over.homMk (Spec.map (CommRingCat.ofHom (ψ : R →+* S))) (by
  simp only [Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap])

def v254319 (k R : Type) [Field k] [Fintype k] [CommRing R] [Algebra k R] (m : ℕ) : spec k R ⟶ spec k R :=
  w756521 (FiniteField.frobeniusAlgHom k R ^ m)

def w272833 {k : Type} [CommRing k] (G : w873680 k) (n : ℕ) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω], {P : spec k Ω ⟶ G.X | P ^ n = 1}.Finite

def w086029 {S : Scheme.{0}} (X : Over S) : Prop := LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom

def w431135 {k R : Type} [Field k] [CommRing R] [Algebra k R] (f : R →ₐ[k] v251379 k) : Prop :=
  Algebra.FiniteType k R ∧ v910903 k ∈ f.range ∧ ∀ y, f y ∈ v942309 (v910903 k)

def v732650 : Prop := ∀ (k K : Type) [CommRing k] [Field K] [Algebra k K] (G : w873680 k) (n : ℕ)
  (v : spec k (DualNumber K) ⟶ G.X), (n : K) ≠ 0 → w756521 (TrivSqZeroExt.fstHom k K K) ≫ v = 1 → v ^ n = 1 → v = 1

def w870039 : Prop := ∀ (k : Type) [Field k] (Z : Over (Spec (.of k))), w086029 Z →
  (∀ (Ω : Type) [Field Ω] [Algebra k Ω], Finite (spec k Ω ⟶ Z)) ∨ ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R)
    (j : spec k R ⟶ Z) (f : R →ₐ[k] v251379 k), IsOpenImmersion j.left ∧ w431135 f

def w786035 : Prop := ∀ (k : Type) [Field k] (G : w873680 k) (n : ℕ), w086029 G.X → w272833 G n ∨
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (j : spec k R ⟶ G.X) (f : R →ₐ[k] v251379 k),
    IsImmersion j.left ∧ j ^ n = 1 ∧ w431135 f

def w504818 : Prop := ∀ (k : Type) [Field k] (G : w873680 k) [IsCommMonObj G.X] (n : ℕ), w086029 G.X →
  (n : k) ≠ 0 → w272833 G n

def Lift : Prop := ∀ (k O K : Type) [CommRing k] [CommRing O] [IsDomain O] [ValuationRing O] [Field K] [Algebra k O]
  [Algebra k K] [Algebra O K] [IsScalarTower k O K] [IsFractionRing O K] (X : Over (Spec (.of k))), IsProper X.hom →
    Bijective fun P : spec k O ⟶ X => w756521 (IsScalarTower.toAlgHom k O K) ≫ P

def w806029 : Prop := ∀ (k Ω : Type) [CommRing k] [Field Ω] [Algebra k Ω] (X : Over (Spec (.of k)))
  (P : spec k Ω ⟶ X), LocallyOfFiniteType X.hom → ∃ s : Set Ω, s.Finite ∧
    ∀ σ τ : Ω →ₐ[k] Ω, w756521 σ ≫ P = w756521 τ ≫ P ↔ ∀ x ∈ s, σ x = τ x

def w877643 : Prop := ∀ (k : Type) [Field k] [Fintype k] (B : w864268 k) (m : ℕ)
  (x : spec k B.v777681 ⟶ B.toOver), 0 < m → x.left = B.toOver.left.fromSpecStalk (genericPoint _) →
    ∃ j : B.v777681 →ₐ[k] B.v777681, v254319 k _ m ≫ x = (w756521 j ≫ x) * x

def w805659 : Prop := ∀ (k Ω : Type) [Field k] [Fintype k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (B : w864268 k)
  (m : ℕ) (P : spec k Ω ⟶ B.toOver), 0 < m → ∃ Q, v254319 k Ω m ≫ Q = P * Q

def v760493 : Prop := ∀ (k Ω : Type) [Field k] [Fintype k] [Field Ω] [Algebra k Ω] (B : w864268 k)
  (O : ValuationSubring Ω), (∀ c, algebraMap k Ω c ∈ O) → ∃ N : Subgroup (spec k Ω ⟶ B.toOver),
    (∀ (σ τ : Ω →ₐ[k] Ω) Q, v154270 O σ τ → (w756521 σ ≫ Q) / (w756521 τ ≫ Q) ∈ N) ∧
    ∀ (m : ℕ) c, 0 < m → v254319 k Ω m ≫ c = c → (c ∈ N → c = 1) ∧ ∀ (R : Type) [CommRing R] [Algebra k R]
      (j : spec k R ⟶ B.toOver) (f : R →ₐ[k] Ω), IsImmersion j.left → (∀ y, f y ∈ O) → (w756521 f ≫ j) / c ∈ N →
        ∃ g : R →ₐ[k] Ω, w756521 g ≫ j = c ∧ ∀ y, IsAlgebraic k (g y) ∧ f y - g y ∈ O.nonunits

def w696069 : Prop := ∀ (k : Type) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
  (B : w864268 k), w272833 (.mk B.toOver) p

def w118625 : Prop := ∀ (R S : Type) [CommRing R] [CommRing S] (e : R →+* S) (G : w873680 R) (Y : Scheme.{0})
  (y : Y ⟶ Spec (.of S)) (y' : Y ⟶ Spec (.of R)), y ≫ Spec.map (CommRingCat.ofHom e) = y' →
    ∃ φ : (Over.mk y ⟶ (v288993 e G).X) ≃* (Over.mk y' ⟶ G.X), ∀ P, (φ P).left = P.left ≫ pullback.fst _ _

def w136886 : Prop := ∀ (k : Type) [Field k] (T : w873680 k) (n : ℕ), w267092 T → n ≠ 0 → w272833 T n

def w824313 : Prop := ∀ (k : Type) [Field k] (G₀ G : w873680 k) [IsCommMonObj G.X] (j : G₀ ⟶ G) (n : ℕ),
  w086029 G.X → IsOpenImmersion j.hom.hom.left → w272833 G₀ n → w272833 G n

def w169252 : Prop := ∀ (k : Type) [Field k] [Finite k] (G : w873680 k) [IsCommMonObj G.X] (n : ℕ),
  w086029 G.X → w240320 G → n ≠ 0 → w272833 G n

def w574544 : Prop := ∀ (k R : Type) [Field k] [CommRing R] [Algebra R k] (A : w864268 k)
  (𝒩 : w611878 A R) (law : GrpObj (Over.mk 𝒩.hom)), Injective (algebraMap R k) → w408901 𝒩 law →
    IsCommMonObj (Over.mk 𝒩.hom) ∧
      ∀ n : ℕ, 𝒩.w630204 ≫ (𝟙 (Over.mk 𝒩.hom) ^ n).left = (𝟙 A.toOver ^ n).left ≫ 𝒩.w630204

def w339849 : Prop := ∀ (X Y : Scheme.{0}) (f : X ⟶ Y), LocallyOfFiniteType f →
  (∀ (Ω : Type) [Field Ω] (Q : Spec (.of Ω) ⟶ Y), {P | P ≫ f = Q}.Finite) → LocallyQuasiFinite f

def w167894 : Prop := w870039 → w786035
def w635582 : Prop := w187248 → v732650 → w786035 → w504818
def w502751 : Prop := w187248 → w012319 → w877643
def w610643 : Prop := w257916 → Lift → w877643 → w805659
def w708268 : Prop := Lift → v760493
def w250251 : Prop :=
  w625081 → w733608 → w786035 → w806029 → w805659 → v760493 → w696069
def w334715 : Prop := w118625 → w136886
def w465991 : Prop := w504818 → w696069 → w136886 → w824313 → w169252
def w357394 : Prop := w118625 → w574544
def w016321 : Prop := w118625 → w504818 → w169252 → w574544 → w339849 → v162989
def w421869 : Prop := w118625 → w314513

end w439130.w611278.w732448
