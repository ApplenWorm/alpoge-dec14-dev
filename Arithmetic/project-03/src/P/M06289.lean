module
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Sets.Opens

@[expose] public section

noncomputable section

namespace w439130.w056416

open scoped ContDiff
open TopologicalSpace

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def w999892 (U : Opens (ι → ℂ)) : Subalgebra ℂ (U → ℂ) where
  carrier := {f | ∃ F : (ι → ℂ) → ℂ, ContDiffOn ℂ ∞ F U ∧ ∀ x : U, f x = F x}
  mul_mem' := by
    rintro f f' ⟨F, hF, h⟩ ⟨F', hF', h'⟩
    exact ⟨fun x => F x * F' x, hF.mul hF', fun x => by simp [h, h']⟩
  add_mem' := by
    rintro f f' ⟨F, hF, h⟩ ⟨F', hF', h'⟩
    exact ⟨fun x => F x + F' x, hF.add hF', fun x => by simp [h, h']⟩
  algebraMap_mem' r := ⟨fun _ => r, contDiffOn_const, fun _ => rfl⟩

variable {U : Opens (ι → ℂ)} {V : Opens (κ → ℂ)}

def w999892.w338039 (F : (ι → ℂ) → ℂ) (hF : ContDiffOn ℂ ∞ F U) : w999892 U :=
  ⟨fun x => F x, F, hF, fun _ => rfl⟩

def w999892.v973109 (f : w999892 U) : (ι → ℂ) → ℂ := Function.extend Subtype.val f.1 0

@[simp]
theorem w999892.w748008 (f : w999892 U) (x : U) : w999892.v973109 f x = f.1 x :=
  Subtype.val_injective.extend_apply _ _ x

theorem w999892.w124842 (f : w999892 U) : ContDiffOn ℂ ∞ (w999892.v973109 f) U := by
  obtain ⟨F, hF, h⟩ := f.2
  exact hF.congr fun x hx => (w999892.w748008 f ⟨x, hx⟩).trans (h ⟨x, hx⟩)

theorem w999892.w657559 (f : w999892 U) {x : ι → ℂ} (hx : x ∈ U) :
    DifferentiableAt ℂ (w999892.v973109 f) x :=
  ((w999892.w124842 f).contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)

theorem w999892.v887515 (f : w999892 U) : Continuous f.1 := by
  have h := (w999892.w124842 f).continuousOn
  rw [continuousOn_iff_continuous_domRestrict] at h
  convert h using 1
  funext x
  simp

theorem w999892.w209962 (f : w999892 U) {F : (ι → ℂ) → ℂ} (h : ∀ x : U, f.1 x = F x) (x : U) :
    fderiv ℂ (w999892.v973109 f) x = fderiv ℂ F x := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [U.isOpen.mem_nhds x.2] with y hy
  exact (w999892.w748008 f ⟨y, hy⟩).trans (h ⟨y, hy⟩)

theorem w999892.w174785 (f : w999892 U) (v : ι → ℂ) :
    ContDiffOn ℂ ∞ (fun x => fderiv ℂ (w999892.v973109 f) x v) U := by
  exact ((w999892.w124842 f).fderiv_of_isOpen U.isOpen (by simp)).clm_apply contDiffOn_const

def w999892.w459871 (U : Opens (ι → ℂ)) (v : ι → ℂ) : Derivation ℂ (w999892 U) (w999892 U) where
  toFun f := w999892.w338039 _ (w999892.w174785 f v)
  map_add' f g := by
    apply Subtype.ext
    funext x
    change fderiv ℂ (w999892.v973109 (f + g)) x v =
      fderiv ℂ (w999892.v973109 f) x v + fderiv ℂ (w999892.v973109 g) x v
    rw [w999892.w209962 (f + g) (F := w999892.v973109 f + w999892.v973109 g)
      (fun y => by simp) x, ((w999892.w657559 f x.2).hasFDerivAt.add
      (w999892.w657559 g x.2).hasFDerivAt).fderiv]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext x
    change fderiv ℂ (w999892.v973109 (c • f)) x v = c * fderiv ℂ (w999892.v973109 f) x v
    rw [w999892.w209962 (c • f) (F := fun y => c * w999892.v973109 f y) (fun y => by simp) x,
      ((w999892.w657559 f x.2).hasFDerivAt.const_mul c).fderiv]
    rfl
  map_one_eq_zero' := Subtype.ext <| funext fun x => show fderiv ℂ (w999892.v973109 1) x v = 0 by
    rw [w999892.w209962 1 (F := fun _ => 1) (fun y => rfl) x, (hasFDerivAt_const (1 : ℂ) _).fderiv]
    rfl
  leibniz' f g := Subtype.ext <| funext fun x => show fderiv ℂ (w999892.v973109 (f * g)) x v =
      f.1 x * fderiv ℂ (w999892.v973109 g) x v + g.1 x * fderiv ℂ (w999892.v973109 f) x v by
    rw [w999892.w209962 (f * g) (F := w999892.v973109 f * w999892.v973109 g)
      (fun y => by simp) x, ((w999892.w657559 f x.2).hasFDerivAt.mul
      (w999892.w657559 g x.2).hasFDerivAt).fderiv]
    simp

theorem w999892.w204094 (v : ι → ℂ) (f : w999892 U) (x : U) :
    (w999892.w459871 U v f).1 x = fderiv ℂ (w999892.v973109 f) x v := rfl

theorem w999892.w521372 (v : ι → ℂ) (f : w999892 U) {F : (ι → ℂ) → ℂ}
    (h : ∀ x : U, f.1 x = F x) (x : U) {d : ℂ} (hd : HasDerivAt (fun t : ℂ => F (x.1 + t • v)) d 0) :
    (w999892.w459871 U v f).1 x = d := by
  rw [w999892.w204094, w999892.w209962 f h]
  have hF : DifferentiableAt ℂ F x := by
    refine (w999892.w657559 f x.2).congr_of_eventuallyEq ?_
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    exact (h ⟨y, hy⟩).symm.trans (w999892.w748008 f ⟨y, hy⟩).symm
  have hl : HasDerivAt (fun t : ℂ => x.1 + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x.1
  have hF' : HasFDerivAt F (fderiv ℂ F x) (x.1 + (0 : ℂ) • v) := by
    simpa using hF.hasFDerivAt
  exact (hF'.comp_hasDerivAt (0 : ℂ) hl).unique hd

def w999892.v080867 (x : U) : w999892 U →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : U => ℂ) x).comp (w999892 U).val

def w999892.v576004 (Φ : (ι → ℂ) → κ → ℂ) (hΦ : ContDiffOn ℂ ∞ Φ U) (hm : Set.MapsTo Φ U V) :
    w999892 V →ₐ[ℂ] w999892 U where
  toFun f := ⟨fun x => f.1 ⟨Φ x, hm x.2⟩, fun x => w999892.v973109 f (Φ x),
    (w999892.w124842 f).comp hΦ hm, fun x => (w999892.w748008 f ⟨Φ x, hm x.2⟩).symm⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def w999892.v882934 [DecidableEq ι] (f : ι → w999892 U) : w999892 U :=
  (Matrix.of fun s t : ι => w999892.w459871 U (Pi.single t 1) (f s)).det

theorem w999892.w506424 [DecidableEq ι] (f : ι → w999892 U) (x : U) :
    (w999892.v882934 f).1 x =
      (Matrix.of fun s t : ι => fderiv ℂ (w999892.v973109 (f s)) x (Pi.single t 1)).det :=
  AlgHom.map_det (w999892.v080867 x) (Matrix.of fun s t : ι => w999892.w459871 U (Pi.single t 1) (f s))

theorem w999892.w352807 [DecidableEq ι] {U' : Opens (ι → ℂ)} (Φ : (ι → ℂ) → ι → ℂ)
    (hΦ : ContDiffOn ℂ ∞ Φ U) (hm : Set.MapsTo Φ U U') (f : ι → w999892 U') (x : U) :
    (w999892.v882934 fun s => w999892.v576004 Φ hΦ hm (f s)).1 x =
      (w999892.v882934 f).1 ⟨Φ x, hm x.2⟩ * LinearMap.det (fderiv ℂ Φ x : (ι → ℂ) →ₗ[ℂ] ι → ℂ) := by
  set L : (ι → ℂ) →ₗ[ℂ] ι → ℂ :=
    LinearMap.pi fun s => (fderiv ℂ (w999892.v973109 (f s)) (Φ x) : (ι → ℂ) →ₗ[ℂ] ℂ) with hL
  have w609280 : DifferentiableAt ℂ Φ x :=
    (hΦ.contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)
  have hA : (Matrix.of fun s t : ι => fderiv ℂ (w999892.v973109 (f s)) (Φ x) (Pi.single t 1)) =
      LinearMap.toMatrix' L := by
    ext s t
    simp [LinearMap.toMatrix'_apply, L]
  rw [w999892.w506424, w999892.w506424, ← LinearMap.det_toMatrix', hA, ← Matrix.det_mul,
    ← LinearMap.toMatrix'_comp]
  congr 1
  ext s t
  have w596599 : ∀ y : U, (w999892.v576004 Φ hΦ hm (f s)).1 y = (w999892.v973109 (f s) ∘ Φ) y :=
    fun y => (w999892.w748008 (f s) ⟨Φ y, hm y.2⟩).symm
  rw [Matrix.of_apply, w999892.w209962 _ w596599 x,
    fderiv_comp (x : ι → ℂ) (w999892.w657559 (f s) (hm x.2)) w609280]
  simp [LinearMap.toMatrix'_apply, L]

theorem w999892.w522625 (hU : Convex ℝ (U : Set (ι → ℂ))) (f : w999892 U) (x : U)
    (h : ∀ᶠ y in nhds x, f.1 y = 0) : f = 0 := by
  apply Subtype.ext
  funext y
  change f.1 y = 0
  set ℓ : ℂ → ι → ℂ := fun t => x.1 + t • (y.1 - x.1) with hℓ
  have w033673 : Continuous ℓ := by fun_prop
  set S : Set ℂ := ℓ ⁻¹' U with hS
  have hSo : IsOpen S := U.isOpen.preimage w033673
  have hSc : Convex ℝ S := by
    intro a ha b hb θ μ hθ hμ w993775
    have w281909 : (θ : ℂ) + μ = 1 := by exact_mod_cast w993775
    have key : ℓ (θ • a + μ • b) = θ • ℓ a + μ • ℓ b := by
      funext i
      simp only [hℓ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul]
      linear_combination (x.1 i) * w281909.symm
    change ℓ (θ • a + μ • b) ∈ (U : Set (ι → ℂ))
    rw [key]
    exact hU ha hb hθ hμ w993775
  have h0 : (0 : ℂ) ∈ S := by simp [hS, hℓ]
  have h1 : (1 : ℂ) ∈ S := by simp [hS, hℓ]
  have hd : DifferentiableOn ℂ (fun t => w999892.v973109 f (ℓ t)) S := fun t ht =>
    ((w999892.w657559 f ht).comp t (by fun_prop : DifferentiableAt ℂ ℓ t)).differentiableWithinAt
  have hx : ∀ᶠ z in nhds x.1, w999892.v973109 f z = 0 := by
    rw [nhds_subtype_eq_comap, Filter.eventually_comap] at h
    filter_upwards [h, U.isOpen.mem_nhds x.2] with z hz w453528
    rw [show z = (⟨z, w453528⟩ : U).1 from rfl, w999892.w748008]
    exact hz _ rfl
  have ht : Filter.Tendsto ℓ (nhds 0) (nhds x.1) := by
    simpa [hℓ] using w033673.tendsto 0
  have hz := (hd.analyticOnNhd hSo).eqOn_zero_of_preconnected_of_eventuallyEq_zero hSc.isPreconnected h0
    (ht.eventually hx) h1
  simpa [hℓ] using hz

theorem w999892.v951006 (hU : Convex ℝ (U : Set (ι → ℂ))) (w713276 : (U : Set (ι → ℂ)).Nonempty) :
    IsDomain (w999892 U) := by
  obtain ⟨x₀, hx₀⟩ := w713276
  have : Nontrivial (w999892 U) := ⟨⟨0, 1, fun h => by
    have := congrArg (fun f : w999892 U => f.1 ⟨x₀, hx₀⟩) h
    simp at this⟩⟩
  have : NoZeroDivisors (w999892 U) := ⟨fun {f g} hfg => by
    by_contra hc
    obtain ⟨x, hx⟩ : ∃ x : U, f.1 x ≠ 0 := by
      by_contra hf
      exact hc (Or.inl (Subtype.ext (funext fun y => not_not.1 fun hy => hf ⟨y, hy⟩)))
    refine hc (Or.inr ?_)
    refine (w999892.w522625 hU g x ?_)
    filter_upwards [(w999892.v887515 f).continuousAt.eventually_ne hx] with y hy
    have : f.1 y * g.1 y = 0 := congrArg (fun k : w999892 U => k.1 y) hfg
    exact (mul_eq_zero.1 this).resolve_left hy⟩
  exact NoZeroDivisors.to_isDomain _

end w439130.w056416
