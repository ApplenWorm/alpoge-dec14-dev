import Mathlib.Analysis.Calculus.FDeriv.Mul
import P.M05755

section
open w403962.w864268
namespace w403962.w730781

open CategoryTheory AlgebraicGeometry MvPolynomial Topology
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def w780272 {J : Type} {ι : J → Type} (U : Set E) (g : ∀ j, E → ι j → ℂ) : Prop :=
  ∀ u ∈ U, ∀ u' ∈ U, (∀ j, ∃ c : ℂ, g j u' = c • g j u) →
    ∀ N ∈ 𝓝 u, ∀ᶠ w in 𝓝 u', ∃ w' ∈ N, ∀ j, ∃ c : ℂ, g j w = c • g j w'

end

def w793792 {A Ω α J κ : Type} [CommRing A] [Field Ω] {ι : J → Type} (e : A →+* Ω)
    (x : α → ∀ j, ι j → Ω) (y : α → κ → Ω) : Prop :=
  ∀ a₀, ∃ (p : κ → MvPolynomial (Σ j, ι j) A) (d : J →₀ ℕ),
    (∀ k, IsWeightedHomogeneous (fun s : Σ j, ι j => Finsupp.single s.1 1) (p k) d) ∧
    (fun k => eval₂ e (fun s => x a₀ s.1 s.2) (p k)) ≠ 0 ∧
    ∀ a, ∃ c : Ω, (fun k => eval₂ e (fun s => x a s.1 s.2) (p k)) = c • y a

variable {K : Type} [Field K]

structure w150003 (X : Over (Spec (.of K))) (ι : Type) where
  U : ι → X.left.Opens
  t : ∀ j, ι → Γ(X.left, U j)
  w255389 : ∀ j, IsAffineOpen (U j)
  cover : ⨆ j, U j = ⊤
  one : ∀ j, t j j = 1
  inf : ∀ i j, U j ⊓ U i = X.left.basicOpen (t j i)
  mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ X.left) i j k, ⊤ ≤ P ⁻¹ᵁ U i →
    ⊤ ≤ P ⁻¹ᵁ U j → w331436 P (U j) (t j k) = w331436 P (U j) (t j i) * w331436 P
      (U i) (t i k)
  gen : ∀ j (s : Γ(X.left, U j)), ∃ p : MvPolynomial ι K, ∀ (R : Type) [CommRing R]
    (e : K →+* R) (P : w475538 e ⟶ X), ⊤ ≤ P.left ⁻¹ᵁ U j →
      w331436 P.left (U j) s = eval₂ e (fun i => w331436 P.left (U j) (t j i)) p

def w150003.w511621 {X : Over (Spec (.of K))} {ι : Type} (c : w150003 X ι)
    {R : Type} [CommRing R]
    (P : Spec (.of R) ⟶ X.left) (x : ι → R) : Prop :=
  ∃ j, ⊤ ≤ P ⁻¹ᵁ c.U j ∧ IsUnit (x j) ∧ ∀ i, x i = x j * w331436 P (c.U j) (c.t j i)

def w070743 {T : Scheme} {Ω : Type} [Field Ω] (S : Set (Spec (.of Ω) ⟶ T)) : Prop :=
  ∀ C V : Set T, IsClosed C → IsOpen V → (C ∩ V).Nonempty → ∃ P ∈ S, Set.range P ⊆ C ∩ V

end w403962.w730781

end

section
open w403962.w864268
namespace w403962.w730781

open CategoryTheory AlgebraicGeometry Limits MvPolynomial
section
variable {R S : Type} [CommRing R] [CommRing S] {Y : Scheme.{0}} {U : Y.Opens}
    {P Q : Spec (.of R) ⟶ Y}

noncomputable def w956114 (h : ⊤ ≤ P ⁻¹ᵁ U) : Γ(Y, U) →+* R :=
  (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

theorem w086109 (h : ⊤ ≤ P ⁻¹ᵁ U) (s) : w331436 P U s = w956114 h s :=
  dite_eq_left h

theorem w968231 (h : ⊤ ≤ P ⁻¹ᵁ U) (w : R →+* S) :
    ⊤ ≤ (w894328 w ≫ P) ⁻¹ᵁ U ∧ ∀ s,
      w331436 (w894328 w ≫ P) U s = w (w331436 P U s) := by
  have h' : ⊤ ≤ (w894328 w ≫ P) ⁻¹ᵁ U := fun x _ => h (Set.mem_univ (w894328 w x))
  refine ⟨h', fun s => ?_⟩
  rw [w331436, w331436, dite_eq_left h, dite_eq_left h',
    ← Scheme.Hom.appLE_comp_appLE (w894328 w) P U ⊤ ⊤ h le_rfl]
  exact congrArg (fun f => f.hom (P.appLE U ⊤ h s))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom w))

theorem w452623 (hU : IsAffineOpen U) (h : ⊤ ≤ P ⁻¹ᵁ U) :
    w894328 (w956114 h) ≫ hU.fromSpec = P := by
  have := IsAffineOpen.SpecMap_appLE_fromSpec P hU (isAffineOpen_top _) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at this
  change Spec.map (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, this, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id,
    Spec.map_id, Category.id_comp]

theorem w011542 (hU : IsAffineOpen U) (h : ⊤ ≤ P ⁻¹ᵁ U) (h' : ⊤ ≤ Q ⁻¹ᵁ U)
    (e : ∀ s, w331436 P U s = w331436 Q U s) : P = Q := by
  rw [← w452623 hU h, ← w452623 hU h',
    show w956114 h = w956114 h' from RingHom.ext fun s => by
    rw [← w086109, ← w086109, e]]

theorem w892866 (hU : IsAffineOpen U) (φ : Γ(Y, U) →+* R) :
    ⊤ ≤ (w894328 φ ≫ hU.fromSpec) ⁻¹ᵁ U ∧ ∀ s,
      w331436 (w894328 φ ≫ hU.fromSpec) U s = φ s := by
  have h : ⊤ ≤ (w894328 φ ≫ hU.fromSpec) ⁻¹ᵁ U := by
    rw [Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self]
    exact le_rfl
  refine ⟨h, fun s => ?_⟩
  have := Spec.map_injective ((cancel_mono hU.fromSpec).1 (w452623 hU h))
  rw [w086109 h]
  exact congrArg (fun f => f.hom s) this

theorem w459885 (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s ↔ IsUnit (w331436 P U s) := by
  have := Scheme.basicOpen_appLE P ⊤ U h s
  rw [top_inf_eq, basicOpen_eq_of_affine'] at this
  rw [← this, w331436, dite_eq_left h]
  generalize (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) = r
  refine ⟨fun k => by_contra fun n => ?_,
    fun k p _ m => p.2.ne_top (Ideal.eq_top_of_isUnit_mem _ m k)⟩
  obtain ⟨I, hI, m⟩ := exists_max_ideal_of_mem_nonunits n
  exact k (Set.mem_univ (⟨I, hI.isPrime⟩ : PrimeSpectrum R)) m

end

variable {K : Type} [Field K] {X : Over (Spec (.of K))} {ι : Type} (c : w150003 X ι)

theorem w150003.w887413 {R : Type} [CommRing R] [IsLocalRing R]
    (P : Spec (.of R) ⟶ X.left) :
    ∃ x, c.w511621 P x := by
  have : P (IsLocalRing.closedPoint R) ∈ ⨆ j, c.U j := by rw [c.cover]; trivial
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 this
  have h := (Scheme.preimage_eq_top_of_closedPoint_mem P hj).ge
  have e : w331436 P (c.U j) (c.t j j) = 1 := by rw [c.one, w086109 h, map_one]
  exact ⟨fun i => w331436 P (c.U j) (c.t j i), j, h, by simp [e], fun i => by simp [e]⟩

theorem w150003.w511621.w667821 {R : Type} [CommRing R] {P : Spec (.of R) ⟶ X.left} {x : ι →
    R}
    (h : c.w511621 P x) (j : ι) : (⊤ ≤ P ⁻¹ᵁ c.U j ↔ IsUnit (x j)) ∧
      (IsUnit (x j) → ∀ i, x i = x j * w331436 P (c.U j) (c.t j i)) := by
  obtain ⟨k, h1, h2, h3⟩ := h
  have e : ⊤ ≤ P ⁻¹ᵁ c.U j ↔ IsUnit (x j) := by
    rw [h3 j, IsUnit.mul_iff, and_iff_right h2, ← w459885 h1, ← c.inf,
      Scheme.Hom.preimage_inf, le_inf_iff,
      and_iff_right h1]
  refine ⟨e, fun u i => ?_⟩
  rw [h3 i, h3 j, c.mul R P j k i (e.2 u) h1, mul_assoc]

theorem w150003.w511621.w690989 {R : Type} [CommRing R] {P : Spec (.of R) ⟶ X.left}
    {x y : ι → R}
    (h : c.w511621 P x) : c.w511621 P y ↔ ∃ a : Rˣ, y = a • x := by
  constructor
  · rintro ⟨j, h1, ⟨b, hb⟩, h3⟩
    obtain ⟨w456038, w475049⟩ := h.w667821 c j
    obtain ⟨a, ha⟩ := w456038.1 h1
    refine ⟨b * a⁻¹, funext fun i => ?_⟩
    rw [h3 i, Pi.smul_apply, w475049 ⟨a, ha⟩ i, ← ha, ← hb, Units.smul_def, smul_eq_mul, Units.val_mul,
      mul_assoc, Units.inv_mul_cancel_left]
  · rintro ⟨a, rfl⟩
    obtain ⟨j, h1, h2, h3⟩ := h
    refine ⟨j, h1, a.isUnit.mul h2, fun i => ?_⟩
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul]
    rw [h3 i, mul_assoc]

theorem w150003.w511621.map {R R' : Type} [CommRing R] [CommRing R'] (ψ : R →+* R')
    {P : Spec (.of R) ⟶ X.left} {x : ι → R} (h : c.w511621 P x) :
    c.w511621 (w894328 ψ ≫ P) fun i => ψ (x i) := by
  obtain ⟨j, h1, h2, h3⟩ := h
  obtain ⟨w456038, w475049⟩ := w968231 h1 ψ
  exact ⟨j, w456038, h2.map ψ, fun i => by rw [w475049, ← map_mul, ← h3]⟩

theorem w150003.w511621.ext {R : Type} [CommRing R] {e : K →+* R}
    {P Q : w475538 e ⟶ X} {x : ι → R}
    (h : c.w511621 P.left x) (k : c.w511621 Q.left x) : P = Q := by
  obtain ⟨j, h1, h2, h3⟩ := h
  obtain ⟨w456038, w475049⟩ := k.w667821 c j
  refine Over.OverMorphism.ext (w011542 (c.w255389 j) h1 (w456038.2 h2) fun s => ?_)
  obtain ⟨p, hp⟩ := c.gen j s
  rw [hp R e P h1, hp R e Q (w456038.2 h2)]
  exact congrArg (eval₂ e · p) (funext fun i => h2.mul_left_cancel ((h3 i).symm.trans (w475049 h2 i)))

theorem w150003.w511621.v478784 {F Ω : Type} [Field F] [Field Ω] (e : K →+* F)
    (ψ : F →+* Ω)
    {P : w475538 (ψ.comp e) ⟶ X} {x : ι → F} (h : c.w511621 P.left fun i => ψ (x i)) :
    ∃ Q : w475538 e ⟶ X, c.w511621 Q.left x ∧ w894328 ψ ≫ Q.left = P.left := by
  obtain ⟨j, h1, h2, h3⟩ := h
  have e1 : ∀ s, ∃ y, ψ y = w956114 h1 s := fun s => by
    obtain ⟨p, hp⟩ := c.gen j s
    refine ⟨eval₂ e (fun i => x i / x j) p, ?_⟩
    rw [← w086109, hp Ω _ P h1, eval₂_comp_left]
    refine congrArg (eval₂ _ · p) (funext fun i => ?_)
    rw [Function.comp_apply, map_div₀, div_eq_iff h2.ne_zero, mul_comm]
    exact h3 i
  choose f hf using e1
  let φ : Γ(X.left, c.U j) →+* F :=
    { toFun := f
      map_one' := ψ.injective (by simp [hf])
      map_mul' a b := ψ.injective (by simp [hf])
      map_zero' := ψ.injective (by simp [hf])
      map_add' a b := ψ.injective (by simp [hf]) }
  obtain ⟨w456038, w475049⟩ := w892866 (c.w255389 j) φ
  have e2 : w894328 ψ ≫ w894328 φ ≫ (c.w255389 j).fromSpec = P.left := by
    rw [← w452623 (c.w255389 j) h1,
      show w956114 h1 = ψ.comp φ from RingHom.ext fun s => (hf s).symm,
      ← Category.assoc]
    exact congrArg (· ≫ _) (Spec.map_comp (CommRingCat.ofHom φ) (CommRingCat.ofHom ψ)).symm
  refine ⟨Over.homMk (w894328 φ ≫ (c.w255389 j).fromSpec) ?_, ⟨j, w456038, ?_, fun i => ψ.injective ?_⟩,
    e2⟩
  · obtain ⟨g, hg⟩ := Spec.map_surjective ((w894328 φ ≫ (c.w255389 j).fromSpec) ≫ X.hom)
    have w694113 : Spec.map (g ≫ CommRingCat.ofHom ψ) = w894328 (ψ.comp e) := by
      rw [Spec.map_comp, hg, ← Category.assoc]
      exact (congrArg (· ≫ X.hom) e2).trans (Over.w P)
    have w033666 : g = CommRingCat.ofHom e := CommRingCat.hom_ext (RingHom.ext fun a =>
      ψ.injective (congrArg (fun f => f.hom a) (Spec.map_injective w694113)))
    exact hg.symm.trans (congrArg Spec.map w033666)
  · exact Ne.isUnit fun m => h2.ne_zero (by simp [m])
  · refine (h3 i).trans ?_
    rw [map_mul, w086109 h1, ← hf]
    exact congrArg (fun a => ψ (x j) * ψ a) (w475049 _).symm

theorem w675366 {Ω : Type} [Field Ω] [IsAlgClosed Ω] (e : K →+* Ω)
    (T : Over (Spec (.of K)))
    [LocallyOfFiniteType T.hom] : w070743 (Set.range fun P : w475538 e ⟶ T => P.left) := by
  intro C V hC hV h
  have : JacobsonSpace T.left := LocallyOfFiniteType.jacobsonSpace T.hom
  obtain ⟨x, h1, hx⟩ := nonempty_inter_closedPoints h (hC.isLocallyClosed.inter hV.isLocallyClosed)
  have : IsFinite (T.left.fromSpecResidueField x ≫ T.hom) := by
    have := isClosed_singleton_iff_isClosedImmersion.1 hx
    rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  obtain ⟨g, hg⟩ := Spec.map_surjective (T.left.fromSpecResidueField x ≫ T.hom)
  have i : g.hom.IsIntegral := by
    rw [← IsIntegralHom.SpecMap_iff, hg]
    infer_instance
  let _ := g.hom.toAlgebra
  let _ := e.toAlgebra
  have : Algebra.IsIntegral K (T.left.residueField x) := ⟨i⟩
  let l : T.left.residueField x →ₐ[K] Ω := IsAlgClosed.lift
  refine ⟨_, ⟨Over.homMk (w894328 l.toRingHom ≫ T.left.fromSpecResidueField x) ?_, rfl⟩, ?_⟩
  · rw [Category.assoc, ← hg]
    exact (Spec.map_comp _ _).symm.trans
      (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext l.commutes)))
  · rintro _ ⟨y, rfl⟩
    change T.left.fromSpecResidueField x (w894328 l.toRingHom y) ∈ _
    rwa [Scheme.fromSpecResidueField_apply]

end w403962.w730781

end

namespace w403962.w730781

open CategoryTheory Matrix MvPolynomial

structure w507131 {k G ι : Type} [Field k] (x : G → ι → k) : Prop where
  ne : ∀ a, x a ≠ 0
  inj : ∀ a b (c : k), x a = c • x b → a = b
  closed : ∀ y : ι → k, y ≠ 0 → (∀ p : MvPolynomial ι k,
    (∀ a (c : k), eval (c • x a) p = 0) → eval y p = 0) → ∃ (a : G) (c : k), y = c • x a
  w403806 : ∀ p q : MvPolynomial ι k, (∀ a (c : k), eval (c • x a) (p * q) = 0) →
    (∀ a (c : k), eval (c • x a) p = 0) ∨ ∀ a (c : k), eval (c • x a) q = 0

structure w932857 {k E ι : Type} [Field k] [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι]
    (e : k →+* ℂ) (Λ : AddSubgroup E) (X : E → ι → ℂ) : Prop where
  diff : Differentiable ℂ X
  ne : ∀ z, X z ≠ 0
  inj : ∀ z w, (∃ c : ℂ, X z = c • X w) ↔ z - w ∈ Λ
  w729444 : ∀ z t (c : ℂ), fderiv ℂ X z t = c • X z → t = 0
  w115587 : ∃ C : Set E, IsCompact C ∧ ∀ z, ∃ w ∈ C, z - w ∈ Λ
  alg : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ (c : ℂ) (y : ι → k), X z = c • fun i => e (y i)

def w231516 {A k G ι : Type} [CommRing A] [Field k] [AddCommGroup G] (e : A →+* k)
    (x : G → ι → k) :
    Prop := w793792 e (fun (a : G × G) (j : Fin 2) => x (![a.1, a.2] j)) fun a =>
      x (a.1 - a.2)

end w403962.w730781

section
open w403962.w864268 w403962.v227629
namespace w403962.w730781

open CategoryTheory AlgebraicGeometry MvPolynomial Topology
variable {K : Type} [Field K]

structure w491167 (k : w982096) {G ι : Type} [MulAction (w558530 k) G]
    (x : G → ι → w456366) : Prop where
  nonempty : Nonempty G
  ne : ∀ a, x a ≠ 0
  inj : ∀ a b (c : w456366), x a = c • x b → a = b
  smul : ∀ (g : w558530 k) a, ∃ c : w456366, (fun i => g.1 (x a i)) = c • x (g • a)
  closed : ∀ y : ι → w456366, y ≠ 0 → (∀ p : MvPolynomial ι w456366,
    (∀ a (c : w456366), eval (c • x a) p = 0) → eval y p = 0) → ∃ (a : G) (c : w456366),
      y = c • x a
  w403806 : ∀ p q : MvPolynomial ι w456366, (∀ a (c : w456366), eval (c • x a) (p * q) = 0) →
    (∀ a (c : w456366), eval (c • x a) p = 0) ∨ ∀ a (c : w456366), eval (c • x a) q = 0

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure w208862 (e : w456366 →+* ℂ) (Λ : AddSubgroup E) {ι : Type} [Fintype ι]
    (f : E → ι → ℂ) :
    Prop where
  diff : Differentiable ℂ f
  ne : ∀ z, f z ≠ 0
  inj : ∀ z w, (∃ c : ℂ, f z = c • f w) ↔ z - w ∈ Λ
  w729444 : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  w115587 : ∃ C : Set E, IsCompact C ∧ ∀ z, ∃ w ∈ C, z - w ∈ Λ
  alg : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ (c : ℂ) (y : ι → w456366), f z = c • fun i => e (y i)

def w242698 {Λ : AddSubgroup E} {ι : Type} (f : E → ι → ℂ) (σ : RingAut ℂ)
    (φ : E ⧸ Λ →+ E ⧸ Λ) : Prop :=
  ∀ z w : E, φ z = w → ∃ c : ℂ, (fun i => σ (f z i)) = c • f w

structure w617321 (e : w456366 →+* ℂ) {k : w982096} (A : w667230 k) {ι : Type}
    (c : w150003 A.X ι)
    (Λ : AddSubgroup E) (f : E → ι →
      ℂ) (u : E →+ w765524 A (e.comp (algebraMap k w456366))) : Prop where
  surj : Function.Surjective u
  ker : u.ker = Λ
  co : ∀ z, c.w511621 (u z).v036027 (f z)

end w403962.w730781

end

section
open w403962.v227629
namespace w403962.w730781

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
    [NormedSpace ℂ E']
  {e : w456366 →+* ℂ} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] [DecidableEq J]
    {Λ : AddSubgroup E}
  {Λ' : AddSubgroup E'} {f : E → ι → ℂ} {f' : E' → κ → ℂ} {K : w982096}

omit [Fintype ι] in
private theorem w267749 (a : J → ι → ℂ) (x : J → ι) (j : J) (i : ι) :
    ∏ k, a k (Function.update x j i k) = a j i * ∏ k ∈ Finset.univ.erase j, a k (x k) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

omit [Fintype ι] in
theorem w726824 {a b : J → ι → ℂ} (ha : ∀ j, a j ≠ 0) :
    (∃ c : ℂ, (fun x : J → ι => ∏ j, a j (x j)) = c • fun x : J → ι => ∏ j, b j (x j)) ↔
      ∀ j, ∃ c : ℂ, a j = c • b j := by
  constructor
  · rintro ⟨c, hc⟩ j
    choose x hx using fun j => Function.ne_iff.1 (ha j)
    have A : ∏ k ∈ Finset.univ.erase j, a k (x k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hx k
    refine ⟨c * (∏ k ∈ Finset.univ.erase j, b k (x k)) / ∏ k ∈ Finset.univ.erase j, a k (x k),
      funext fun i => ?_⟩
    have := congrFun hc (Function.update x j i)
    simp only [Pi.smul_apply, smul_eq_mul, w267749] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff A, this]
    ring
  · intro h
    choose c hc using h
    exact ⟨∏ j, c j, funext fun x => by simp [hc, Finset.prod_mul_distrib]⟩

private theorem w556024 {α : Type} (s : Finset α) {g : α → E →
    ℂ} (h : ∀ a, Differentiable ℂ (g a)) :
    Differentiable ℂ fun z => ∏ a ∈ s, g a z := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp only [Finset.prod_cons]; exact (h a).mul ih

theorem w076455 (h : w208862 e Λ f) :
    w208862 e (AddSubgroup.pi Set.univ fun _ : J => Λ)
    fun (z : J → E) (x : J → ι) => ∏ j, f (z j) (x j) := by
  have d : ∀ j i, Differentiable ℂ fun z : J → E => f (z j) i := fun j i =>
    (differentiable_pi.1 h.diff i).comp (differentiable_apply j)
  have w506766 : Differentiable ℂ fun (z : J → E) (x : J → ι) => ∏ j, f (z j) (x j) :=
    differentiable_pi.2 fun x => w556024 _ fun j => d j _
  refine ⟨w506766, fun z => ?_, fun z w => ?_, fun z t c k => ?_, ?_, fun z n hn hz => ?_⟩
  · choose x hx using fun j => Function.ne_iff.1 (h.ne (z j))
    exact Function.ne_iff.2 ⟨x, Finset.prod_ne_zero_iff.2 fun k _ => hx k⟩
  · rw [w726824 fun j => h.ne (z j)]
    simp [h.inj, AddSubgroup.mem_pi]
  · funext j
    choose x hx using fun j => Function.ne_iff.1 (h.ne (z j))
    have A : ∏ k ∈ Finset.univ.erase j, f (z k) (x k) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k _ => hx k
    have w797778 := (w556024 (Finset.univ.erase j) (fun k =>
      d k (x k)) z).hasFDerivAt
    generalize fderiv ℂ (fun z : J → E => ∏ k ∈ Finset.univ.erase j, f (z k) (x k)) z = H at w797778
    refine h.w729444 (z j) (t j) (c - H t / ∏ k ∈ Finset.univ.erase j, f (z k) (x k)) (funext fun i =>
      ?_)
    have a := hasFDerivAt_pi'.1 (w506766 z).hasFDerivAt (Function.update x j i)
    have b := ((hasFDerivAt_pi'.1 (h.diff (z j)).hasFDerivAt i).comp z
      (hasFDerivAt_apply (𝕜 := ℂ) j z)).fun_mul w797778
    simp only [w267749] at a
    have w456038 := DFunLike.congr_fun (a.unique b) t
    have w475049 := congrFun k (Function.update x j i)
    simp only [Pi.smul_apply, smul_eq_mul, w267749] at w475049
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, w475049,
      add_apply, smul_apply, smul_eq_mul,
      Function.comp_apply] at w456038
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -w456038
  · obtain ⟨C, c1, c2⟩ := h.w115587
    refine ⟨Set.pi Set.univ fun _ => C, isCompact_univ_pi fun _ => c1, fun z => ?_⟩
    choose w w247127 w187560 using fun j => c2 (z j)
    exact ⟨w, fun j _ => w247127 j, fun j _ => w187560 j⟩
  · choose c y hy using fun j => h.alg (z j) n hn (hz j trivial)
    exact ⟨∏ j, c j, fun x => ∏ j, y j (x j), funext fun x => by
      simp [hy, Finset.prod_mul_distrib]⟩

end w403962.w730781

end
