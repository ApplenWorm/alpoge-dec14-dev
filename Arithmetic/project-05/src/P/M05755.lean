import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.RingTheory.PicardGroup
import P.M31551

section

section
open w403962.v227629
namespace w403962.w864268

open CategoryTheory AlgebraicGeometry MonObj

structure w667230 (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] w667230.grp w667230.proper w667230.integral
section
variable {F Ω : Type} [Field F] [Field Ω]

instance (A : w667230 F) : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

abbrev w667230.v819083 (A : w667230 F) (i : F →+* Ω) : Type :=
  Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ A.X

def w891620 {A : w667230 F} {i : F →+* Ω} (ψ : RingAut Ω) (P Q : A.v819083 i) : Prop :=
  Spec.map (CommRingCat.ofHom (ψ : Ω →+* Ω)) ≫ P.left = Q.left

end

noncomputable def _root_.w403962.v227629.v243971 {k M : w982096} (h : k ≤ M) :
    w558530 M →* w558530 k :=
  Subgroup.inclusion fun _ hg z hz => hg z (h hz)

end w403962.w864268

end

namespace w403962.w864268

open CategoryTheory AlgebraicGeometry MonObj Limits MonoidalCategory CartesianMonoidalCategory

theorem w384283 {F : Type} [Field F] {X Y : Scheme}
    (u : X ⟶ Y) (s : Y ⟶ Spec (.of F))
    [IsSchemeTheoreticallyDominant u] [QuasiCompact u] [GeometricallyIntegral (u ≫ s)] :
    GeometricallyIntegral s := by
  refine ⟨fun K _ y Z a b h => ?_⟩
  have : Flat a := MorphismProperty.of_isPullback h.flip inferInstance
  have : IsIntegral (pullback u a) := GeometricallyIntegral.geometrically_isIntegral y _ _
    ((IsPullback.of_hasPullback u a).paste_vert h)
  have := IsSchemeTheoreticallyDominant.isReduced (pullback.snd u a)
  have h1 := ((IrreducibleSpace.isIrreducible_univ _).image _
    (pullback.snd u a).continuous.continuousOn).closure
  rw [Set.image_univ, (pullback.snd u a).denseRange.closure_eq] at h1
  have : IrreducibleSpace Z := { isPreirreducible_univ := h1.2, toNonempty := ⟨h1.1.some⟩ }
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

end w403962.w864268

section
open w403962.v227629
namespace w403962.w864268

open CategoryTheory AlgebraicGeometry MonObj Polynomial
section
variable {F Ω : Type} [Field F] [Field Ω] {p : ℕ} [Fact p.Prime]

def _root_.w403962.v227629.w038048 (e : Ω →+* PadicAlgCl p) (q : ℕ) (ψ : RingAut Ω) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (ψ z - z ^ q)‖ < 1

def w667230.w145920 (A : w667230 F) (i : F →+* Ω) (e : Ω →+* PadicAlgCl p) (N : ℕ) :
    Prop :=
  ∀ ψ ∈ w581640 (Set.range i), v227629.w038048 e 1 ψ → ∀ P : A.v819083 i, P ^ N = 1 →
    w891620 ψ P P

end

def w986618 : Prop :=
  ∀ (M : w982096) [NumberField M] (A : w667230 M), ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime]
    (e : w456366 →+* PadicAlgCl p), m < p → ∀ N : ℕ, N.Coprime p →
      A.w145920 (algebraMap M w456366) e N

end w403962.w864268

end

section
open w403962.v227629
namespace w403962.w864268

open CategoryTheory AlgebraicGeometry MonObj
variable {F Ω : Type} [Field F] [Field Ω] {A B : w667230 F} {i : F →+* Ω}

noncomputable def w068237 (ψ : w581640 (Set.range i)) :
    Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ Over.mk (Spec.map (CommRingCat.ofHom i)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (ψ.1 : Ω →+* Ω))) (by
    simp only [Over.mk_left, Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun z => ψ.2 _ ⟨z, rfl⟩)

noncomputable def w276347 (A : w667230 F) (ψ : w581640 (Set.range i)) :
    A.v819083 i →* A.v819083 i where
  toFun P := w068237 ψ ≫ P
  map_one' := MonObj.comp_one _
  map_mul' := MonObj.comp_mul _

theorem w016035 (ψ : w581640 (Set.range i)) {P Q : A.v819083 i} :
    w891620 ψ.1 P Q ↔ w276347 A ψ P = Q :=
  ⟨fun h => Over.OverMorphism.ext h, fun h => by subst h; rfl⟩

end w403962.w864268

end

end

section

section
open w403962.v227629
namespace w403962.w864268

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
section Points
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev w894328 (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev w475538 (i : F →+* R) : Over (Spec (.of F)) := Over.mk (w894328 i)

noncomputable def w985940 {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    w475538 i' ⟶ w475538 i :=
  Over.homMk (w894328 ψ) (by
    simp only [Over.mk_hom, w894328, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end Points

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

def w765524 (A : w667230 F) (i : F →+* R) : Type := Additive (w475538 i ⟶ A.X)

open MonObj in
noncomputable instance (A : w667230 F) (i : F →+* R) : AddCommGroup (w765524 A i) :=
  inferInstanceAs (AddCommGroup (Additive (w475538 i ⟶ A.X)))

def w765524.w361092 {A : w667230 F} {i : F →+* R} (P : w765524 A i) :
    w475538 i ⟶ A.X := Additive.toMul P

noncomputable def w765524.v036027 {A : w667230 F} {i : F →+* R} (P : w765524 A i) :
    Spec (.of R) ⟶ A.X.left :=
  P.w361092.left

theorem w765524.ext {A : w667230 F} {i : F →+* R} {P Q : w765524 A i}
    (h : P.v036027 = Q.v036027) : P = Q :=
  Over.OverMorphism.ext (f := P.w361092) (g := Q.w361092) h

noncomputable def w765524.w560990 (A : w667230 F) {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R')
    (h : ψ.comp i = i') : w765524 A i →+ w765524 A i' where
  toFun P := Additive.ofMul (w985940 ψ h ≫ P.w361092)
  map_zero' := MonObj.comp_one (w985940 ψ h)
  map_add' P Q := MonObj.comp_mul (w985940 ψ h) P.w361092 Q.w361092

noncomputable def w997497 (A : w667230 F) : ℕ :=
  ((topologicalKrullDim A.X.left).unbotD 0).toNat

end Points

variable {K F : w982096}

abbrev w316265 (A : w667230 K) : Type := w765524 A (algebraMap K w456366)

theorem w590157 (g : w558530 K) :
    (g.1 : w456366 →+* w456366).comp (algebraMap K w456366) = algebraMap K w456366 :=
  RingHom.ext fun z => g.2 z z.2

noncomputable instance (A : w667230 K) : DistribMulAction (w558530 K) (w316265 A) where
  smul g P := w765524.w560990 A (g.1 : w456366 →+* w456366) (w590157 g) P
  one_smul P := by
    apply w765524.ext
    show w894328 (RingHom.id w456366) ≫ P.v036027 = _
    simp [w894328]
  mul_smul g h P := by
    apply w765524.ext
    show w894328 ((g.1 : w456366 →+* w456366).comp (h.1 : w456366 →+* w456366)) ≫
      P.v036027 =
      w894328 (g.1 : w456366 →+* w456366) ≫ w894328
        (h.1 : w456366 →+* w456366) ≫ P.v036027
    simp [w894328]
  smul_zero g := map_zero (w765524.w560990 A _ (w590157 g))
  smul_add g := map_add (w765524.w560990 A _ (w590157 g))

abbrev w877358 (K : w982096) := HeightOneSpectrum (𝓞 K)

structure w922753 (w : w877358 K) where
  p : ℕ
  [prime : Fact p.Prime]
  e : w456366 →+* PadicAlgCl p
  above : ∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : w456366)‖ < 1

attribute [instance] w922753.prime

def w898583 (w : w877358 K) (n : ℤ) : Prop := (n : 𝓞 K) ∈ w.asIdeal

noncomputable def w317272 (w : w877358 K) : ℕ := Nat.card (𝓞 K ⧸ w.asIdeal)

def w908950 (w : w877358 K) (g : w558530 K) : Prop :=
  ∃ E : w922753 w, w171965 E.e 1 g.1

end w403962.w864268

end

section
open w403962.v227629
namespace w403962.w864268

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open scoped Polynomial
variable {K F : w982096}
section w681870

open Classical in
noncomputable def w331436 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure w420814 {X : w667230 F} {σ : F →+* ℂ} {I : Type} [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ w765524 X σ) : Prop where
  surj : Function.Surjective u
  w499379 : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).v036027 ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => w331436 (u z).v036027 V s)
      {z | ⊤ ≤ (u z).v036027 ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).v036027 ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => w331436 (u z).v036027 U (t i)) (ContinuousLinearMap.id ℂ
    (I → ℂ)) 0

end w681870

end w403962.w864268

end

section
open w403962.v227629
namespace w403962.w864268

open CategoryTheory AlgebraicGeometry Limits MonObj

theorem w261056 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (g : S →+* T)
    (f : R →+* S) : w894328 g ≫ w894328 f = w894328 (g.comp f) := by
  simp only [w894328, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

section
variable {K F R : Type} [Field K] [Field F] [CommRing R]

theorem w009796 {A : w667230 K} {i : K →+* R} (P : w765524 A i) :
    P.v036027 ≫ A.X.hom = w894328 i :=
  Over.w P.w361092

end

end w403962.w864268

end

section
open w403962.v227629
namespace w403962.w864268

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
variable {K F : w982096}

structure w771560 (X : w667230 K) where
  U : X.X.left.Opens
  t : Fin (w997497 X) → Γ(X.X.left, U)
  exp : ∀ σ : K →+* ℂ, ∃ u : (Fin (w997497 X) → ℂ) →+ w765524 X σ, w420814 t u

def w661184 : Prop := ∀ (K : w982096) (X : w667230 K), Nonempty (w771560 X)

def w913726 : Prop :=
  ∀ (K : w982096) (X : w667230 K) (U : X.X.left.Opens) (t : Fin (w997497 X) →
    Γ(X.X.left, U))
    (σ : K →+* ℂ) (u : (Fin (w997497 X) → ℂ) →+ w765524 X σ), w420814 t u →
    DiscreteTopology u.ker ∧ Submodule.span ℝ (u.ker : Set (Fin (w997497 X) → ℂ)) = ⊤

def w045149 : Prop :=
  ∀ (K : w982096) (X : w667230 K) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (i : K →+* Ω) (n : ℕ),
    n ≠ 0 →
    Nat.card (nsmulAddMonoidHom (α := w765524 X i) n).ker = n ^ (2 * w997497 X)

end w403962.w864268

end

section
open w403962.v227629
namespace w403962.w864268

open NumberField IsDedekindDomain

def w711530 : Prop :=
  ∀ (K : w982096) (A : w667230 K) (n : ℕ), n ≠ 0 →
    Function.Surjective (nsmulAddMonoidHom (α := w316265 A) n) ∧
      Nat.card (nsmulAddMonoidHom (α := w316265 A) n).ker = n ^ (2 * w997497 A)

end w403962.w864268

end

section
open w403962.v227629
namespace w403962.w864268

open NumberField CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F M : w982096}

theorem w865296 {A : w667230 K} (P : w316265 A) :
    ∃ S : Finset w456366, ∀ g : w558530 K, (∀ z ∈ S, g.1 z = z) → g • P = P := by
  classical
  obtain ⟨x⟩ : Nonempty (Spec (.of w456366)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (P.v036027 x))
  have hr : Set.range P.v036027 ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j P.v036027 hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ A.X.hom)
  have e : Spec.map a ≫ j = P.v036027 := by rw [ha, IsOpenImmersion.lift_fac]
  have hft : b.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
    infer_instance
  have hab : b ≫ a = CommRingCat.ofHom (algebraMap K w456366) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact w009796 P
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  refine ⟨T.image a, fun g hg => w765524.ext ?_⟩
  show w894328 (g.1 : w456366 →+* w456366) ≫ P.v036027 = _
  rw [← e, ← Category.assoc, w894328, ← Spec.map_comp]
  congr 2
  ext z
  have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
  show g.1 (a z) = a z
  induction hz using Algebra.adjoin_induction with
  | mem y hy => exact hg _ (Finset.mem_image_of_mem _ hy)
  | algebraMap y =>
    have : a (algebraMap K R y) = y :=
      congrArg (fun f : CommRingCat.of K ⟶ .of w456366 => f y) hab
    rw [this]
    exact g.2 _ y.2
  | add y y' _ _ h h' => rw [map_add, map_add, h, h']
  | mul y y' _ _ h h' => rw [map_mul, map_mul, h, h']

end w403962.w864268

end

namespace w403962.w864268

open CategoryTheory AlgebraicGeometry Matrix
variable {f f' : ℂ → ℂ → ℂ}
section

theorem w281457 {Y : Scheme.{0}} (σ : ℂ →+* ℂ) (x : Spec (.of ℂ) ⟶ Y) (U : Y.Opens)
    (h' : ⊤ ≤ (w894328 σ ≫ x) ⁻¹ᵁ U) :
    ⊤ ≤ x ⁻¹ᵁ U ∧ ∀ s, w331436 (w894328 σ ≫ x) U s = σ (w331436 x U s) := by
  have h : ⊤ ≤ x ⁻¹ᵁ U := fun y _ => by
    have := h' (Set.mem_univ y)
    have e : w894328 σ y = y := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
    change x (w894328 σ y) ∈ U at this
    rwa [e] at this
  refine ⟨h, fun s => ?_⟩
  rw [w331436, w331436, dite_eq_left h', dite_eq_left h,
    ← Scheme.Hom.appLE_comp_appLE (w894328 σ) x _ ⊤ ⊤ h le_rfl]
  exact congrArg (fun g => g.hom (x.appLE _ ⊤ h s))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom σ))

end

end w403962.w864268

section
open w403962.v227629
namespace w403962.w864268

open NumberField
variable {K : w982096}

theorem w693972 (h : w711530) (X : w667230 K) {n : ℕ}
    (hn : n ≠ 0) :
    Finite (nsmulAddMonoidHom (α := w316265 X) n).ker :=
  Nat.finite_of_card_ne_zero (by rw [(h K X n hn).2]; positivity)

theorem w309365 {X : w667230 K} {s : Set (w316265 X)} (hs : s.Finite) :
    ∃ S : Finset w456366, ∀ g : w558530 K, (∀ z ∈ S, g.1 z = z) → ∀ P ∈ s, g • P = P := by
  classical
  choose S hS using fun P : w316265 X => w865296 P
  exact ⟨hs.toFinset.biUnion S, fun g hg P hP => hS P g fun z hz =>
    hg z (Finset.mem_biUnion.2 ⟨P, hs.mem_toFinset.2 hP, hz⟩)⟩

end w403962.w864268

end

section
open w403962.v227629
namespace w403962.w864268

open NumberField
variable {K : w982096}

abbrev w922753.w979290 {w : w877358 K} (E : w922753 w) (g : w558530 K) : Prop :=
  w171965 E.e 1 g.1

end w403962.w864268

end

end
