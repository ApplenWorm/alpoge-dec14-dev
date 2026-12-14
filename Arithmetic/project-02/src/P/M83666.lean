import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.CompletePartialOrder

namespace w403962.w864268.Affine

open CategoryTheory AlgebraicGeometry
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {X : Scheme.{0}}

noncomputable abbrev w155758 (f : R →+* S) : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom f)

theorem w777247 (f : R →+* S) (g : S →+* T) :
    w155758 (g.comp f) = w155758 g ≫ w155758 f := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem w529677 {f g : R →+* S} (h : w155758 f = w155758 g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem w737231 (h : Spec (.of S) ⟶ Spec (.of R)) : ∃ f : R →+* S, h = w155758 f := by
  obtain ⟨f, rfl⟩ := Spec.map_surjective h
  exact ⟨f.hom, rfl⟩

variable (ι : Spec (.of R) ⟶ X) [IsOpenImmersion ι]

theorem w905585 {w w' : R →+* S}
    (h : w155758 w ≫ ι = w155758 w' ≫ ι) : w = w' :=
  w529677 ((cancel_mono ι).1 h)

theorem w868758 (h : Spec (.of S) ⟶ X) (H : Set.range h ⊆ Set.range ι) :
    ∃ w : R →+* S, h = w155758 w ≫ ι := by
  obtain ⟨w, hw⟩ := w737231 (IsOpenImmersion.lift ι h H)
  exact ⟨w, by rw [← hw, IsOpenImmersion.lift_fac]⟩

theorem w513767 [IsLocalRing S] (h : Spec (.of S) ⟶ X)
    (H : h (IsLocalRing.closedPoint S) ∈ Set.range ι) : ∃ w : R →+* S, h = w155758 w ≫ ι := by
  refine w868758 ι h ?_
  rintro _ ⟨q, rfl⟩
  exact ((IsLocalRing.specializes_closedPoint q).map h.continuous).mem_open
    ι.isOpenEmbedding.isOpen_range H

theorem w486501 (h : Spec (.of S) ⟶ X) (f : S)
    (H : ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → h q ∈ Set.range ι) :
    ∃ (g : R → S) (k : R → ℕ), ∀ (Ω : Type) [Field Ω] (z : S →+* Ω), z f ≠ 0 →
      ∃ w : R →+* Ω, w155758 z ≫ h = w155758 w ≫ ι ∧ ∀ a, w a * z f ^ k a = z (g a) := by
  obtain ⟨ρ, hρ⟩ :=
    w868758 ι (w155758 (algebraMap S (Localization.Away f)) ≫ h) (by
    rintro _ ⟨q, rfl⟩
    exact H _ ((PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).le ⟨q, rfl⟩))
  choose k g hg using fun a => IsLocalization.Away.surj f (ρ a)
  refine ⟨g, k, fun Ω _ z hz => ⟨(IsLocalization.Away.lift f hz.isUnit).comp ρ, ?_, fun a => ?_⟩⟩
  · rw [w777247, Category.assoc, ← hρ, ← Category.assoc, ← w777247,
      IsLocalization.Away.lift_comp]
  · simpa using congrArg (IsLocalization.Away.lift f hz.isUnit) (hg a)

theorem w489744 {μ : S →+* T} (hμ : Function.Surjective μ)
    {V : Set (PrimeSpectrum S)}
    (hV : IsOpen V) (h : ∀ q, PrimeSpectrum.comap μ q ∈ V) :
    ∃ f, μ f = 1 ∧ ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → q ∈ V := by
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 hV.isClosed_compl
  have h1 : I.map μ = ⊤ := by
    by_contra h1
    obtain ⟨q, h2, h3⟩ := Ideal.exists_le_maximal _ h1
    exact (hI.ge (Ideal.map_le_iff_le_comap.1 h3) : PrimeSpectrum.comap μ ⟨q, h2.isPrime⟩ ∈ Vᶜ)
      (h _)
  obtain ⟨f, h2, h3⟩ := (Ideal.mem_map_iff_of_surjective μ hμ).1 ((Ideal.eq_top_iff_one _).1 h1)
  exact ⟨f, h3, fun q hq => by_contra fun h4 => hq (hI.le h4 h2)⟩

theorem w475244 {V : Set (PrimeSpectrum S)} (hV : IsOpen V) {q : PrimeSpectrum S}
    (h : q ∈ V) : ∃ f, f ∉ q.asIdeal ∧ ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → q ∈ V := by
  obtain ⟨_, ⟨f, rfl⟩, h1, h2⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open h hV
  exact ⟨f, h1, fun q hq => h2 hq⟩

structure w872641 {M : Type} [CommRing M] (s : X ⟶ Spec (.of M)) where
  R : Type
  [ring : CommRing R]
  [alg : Algebra M R]
  ι : Spec (.of R) ⟶ X
  [w729444 : IsOpenImmersion ι]
  comp : ι ≫ s = w155758 (algebraMap M R)
  n : ℕ
  x : Fin n → R
  gen : Algebra.adjoin M (Set.range x) = ⊤

attribute [instance] w872641.ring w872641.alg w872641.w729444

theorem w949335 {M : Type} [CommRing M] (s : X ⟶ Spec (.of M)) [IsProper s] :
    ∃ (J : Type) (_ : Finite J) (C : J → w872641 s), ∀ y, ∃ j, y ∈ Set.range (C j).ι := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  have h : ∀ y : X, ∃ C : w872641 s, y ∈ Set.range C.ι := fun y => by
    obtain ⟨R, ι, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (U := ⊤) (x := y) trivial
    obtain ⟨a, ha⟩ := w737231 (R := M) (S := R) (ι ≫ s)
    have h1 : LocallyOfFiniteType (w155758 a) := ha ▸ inferInstance
    let _ := a.toAlgebra
    have h2 : Algebra.FiniteType M R :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 h1
    obtain ⟨t, ht⟩ := h2.out
    refine ⟨⟨R, ι, ha, t.card, fun i => t.equivFin.symm i, ?_⟩, hy⟩
    rw [← ht]
    congr 1
    ext z
    exact ⟨fun ⟨i, e⟩ => e ▸ (t.equivFin.symm i).2, fun hz => ⟨t.equivFin ⟨z, hz⟩, by simp⟩⟩
  choose C hC using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => Set.range (C y).ι)
    (fun y => (C y).ι.isOpenEmbedding.isOpen_range) fun y _ => Set.mem_iUnion.2 ⟨y, hC y⟩
  refine ⟨t, inferInstance, fun j => C j, fun y => ?_⟩
  obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
  exact ⟨⟨j, hj⟩, h⟩

theorem w785114 {M Ω : Type} [CommRing M] [Field Ω] (s : X ⟶ Spec (.of M))
    [IsProper s]
    (O : ValuationSubring Ω) (a : M →+* O) (P : Spec (.of Ω) ⟶ X)
    (h : P ≫ s = w155758 (O.subtype.comp a)) :
      ∃ Q : Spec (.of O) ⟶ X, P = w155758 O.subtype ≫ Q := by
  have h1 : ValuativeCriterion.Existence s :=
    (UniversallyClosed.eq_valuativeCriterion.le _ _ s (inferInstanceAs (UniversallyClosed s))).1
  obtain ⟨l, h2, -⟩ := (h1 ⟨O, Ω, P, w155758 a, ⟨h.trans (w777247 _ _)⟩⟩).exists_lift
  exact ⟨l, h2.symm⟩

end w403962.w864268.Affine

namespace w403962.v724242

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter
open scoped Polynomial nonZeroDivisors ComplexConjugate

section Galois
variable {Ω : Type} [Field Ω]

def w523151 (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

abbrev w687479 := AlgebraicClosure ℚ

abbrev w158202 := IntermediateField ℚ w687479

noncomputable abbrev w115993 (k : w158202) := w523151 (k : Set w687479)

def w762857 {p : ℕ} [Fact p.Prime] (e : w687479 →+* PadicAlgCl p) (q : ℕ) (g : RingAut w687479) :
    Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

end Galois

structure w440208 (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] w440208.grp w440208.proper w440208.integral

section w062003
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev w134788 (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev w911320 (i : F →+* R) : Over (Spec (.of F)) := Over.mk (w134788 i)

noncomputable def w376987 {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    w911320 i' ⟶ w911320 i :=
  Over.homMk (w134788 ψ) (by
    simp only [Over.mk_hom, w134788, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end w062003

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

instance (A : w440208 F) : IsCommMonObj A.X :=
  isCommMonObj_of_isProper_of_geometricallyIntegral A.X

def w511088 (A : w440208 F) (i : F →+* R) : Type := Additive (w911320 i ⟶ A.X)

open MonObj in
noncomputable instance (A : w440208 F) (i : F →+* R) : AddCommGroup (w511088 A i) :=
  inferInstanceAs (AddCommGroup (Additive (w911320 i ⟶ A.X)))

def w511088.w361092 {A : w440208 F} {i : F →+* R} (P : w511088 A i) :
    w911320 i ⟶ A.X := Additive.toMul P

noncomputable def w511088.v036027 {A : w440208 F} {i : F →+* R}
    (P : w511088 A i) : Spec (.of R) ⟶ A.X.left :=
  P.w361092.left

theorem w511088.ext {A : w440208 F} {i : F →+* R} {P Q : w511088 A i}
    (h : P.v036027 = Q.v036027) : P = Q :=
  Over.OverMorphism.ext (f := P.w361092) (g := Q.w361092) h

noncomputable def w511088.w560990 (A : w440208 F) {i : F →+* R} {i' : F →+* R'}
    (ψ : R →+* R')
    (h : ψ.comp i = i') : w511088 A i →+ w511088 A i' where
  toFun P := Additive.ofMul (w376987 ψ h ≫ P.w361092)
  map_zero' := MonObj.comp_one (w376987 ψ h)
  map_add' P Q := MonObj.comp_mul (w376987 ψ h) P.w361092 Q.w361092

noncomputable def w752377 (A : w440208 F) : ℕ :=
  ((topologicalKrullDim A.X.left).unbotD 0).toNat

end Points

variable {K : w158202}

abbrev w620177 (A : w440208 K) : Type := w511088 A (algebraMap K w687479)

theorem w001536 (g : w115993 K) :
    (g.1 : w687479 →+* w687479).comp (algebraMap K w687479) = algebraMap K w687479 :=
  RingHom.ext fun z => g.2 z z.2

noncomputable instance (A : w440208 K) :
    DistribMulAction (w115993 K) (w620177 A) where
  smul g P := w511088.w560990 A (g.1 : w687479 →+* w687479) (w001536 g) P
  one_smul P := by
    apply w511088.ext
    show w134788 (RingHom.id w687479) ≫ P.v036027 = _
    simp [w134788]
  mul_smul g h P := by
    apply w511088.ext
    show w134788 ((g.1 : w687479 →+* w687479).comp (h.1 : w687479 →+* w687479)) ≫ P.v036027 =
      w134788 (g.1 : w687479 →+* w687479) ≫ w134788 (h.1 : w687479 →+* w687479) ≫ P.v036027
    simp [w134788]
  smul_zero g := map_zero (w511088.w560990 A _ (w001536 g))
  smul_add g := map_add (w511088.w560990 A _ (w001536 g))

abbrev w745039 (K : w158202) := HeightOneSpectrum (𝓞 K)

structure w758628 (w : w745039 K) where
  p : ℕ
  [prime : Fact p.Prime]
  e : w687479 →+* PadicAlgCl p
  above : ∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : w687479)‖ < 1

attribute [instance] w758628.prime

def w267244 (w : w745039 K) (n : ℤ) : Prop := (n : 𝓞 K) ∈ w.asIdeal

def w073460 (w : w745039 K) (g : w115993 K) : Prop :=
  ∃ E : w758628 w, w762857 E.e 1 g.1

def w611834 (A : w440208 K) (w : w745039 K) (g : w115993 K) : Prop :=
  ∀ (n : ℕ) (P : w620177 A), ¬ w267244 w n → n • P = 0 → g • P = P

def w145920 (A : w440208 K) (w : w745039 K) : Prop :=
  ∀ g, w073460 w g → w611834 A w g

open Classical in
noncomputable def w492717 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure w573454 {F : w158202} {X : w440208 F} {σ : F →+* ℂ} {I : Type}
    [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ w511088 X σ) : Prop where
  surj : Function.Surjective u
  w499379 : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).v036027 ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => w492717 (u z).v036027 V s) {z | ⊤ ≤ (u z).v036027 ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).v036027 ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => w492717 (u z).v036027 U (t i)) (ContinuousLinearMap.id ℂ (I →
    ℂ)) 0

end w403962.v724242
