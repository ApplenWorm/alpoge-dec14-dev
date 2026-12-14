module
public import P.M66442
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Flat.Basic

@[expose] public section

noncomputable section
namespace w439130.v875870
open AlgebraicGeometry CategoryTheory NumberField Module IsLocalRing Filter w439130.V.w052580

abbrev w877358 (F : Type) [Field F] [NumberField F] : Type := InfinitePlace F ⊕ FinitePlace F

namespace w877358
variable {F : Type} [Field F] [NumberField F]

def norm : w877358 F → F → ℝ
  | .inl v, x => v x ^ v.mult
  | .inr v, x => v x

def w370835 : w877358 F → ℝ
  | .inl _ => 0
  | .inr v => Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)

def bound (w : w877358 F) (N : ℕ+) : ℝ := max (w.norm ((N : ℕ) : F)) (w.norm ((N : ℕ) : F))⁻¹

def v367619 {k : Type} [Field k] [NumberField k] [Algebra k F] (w : w877358 F) (v : w877358 k) : Prop :=
  ∀ c : k, w.norm (algebraMap k F c) < 1 ↔ v.norm c < 1
end w877358

def w810027 (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] : ℝ :=
  Real.log |(discr F : ℝ)| / finrank k F - Real.log |(discr k : ℝ)|

def w184522 {R : Type} [CommRing R] [IsLocalRing R] {r : ℕ} (z : Fin r → R) : Prop :=
  (∀ i, z i ∈ maximalIdeal R) ∧ ∀ c : Fin r → R, ∑ i, c i * z i ∈ maximalIdeal R ^ 2 → ∀ i, c i ∈ maximalIdeal R

def w204718 {A : Type} [CommRing A] [IsLocalRing A] (h : A) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R) (_ : Algebra A R),
    Module.Flat A R ∧ Algebra.FormallySmooth A R ∧ (maximalIdeal A).map (algebraMap A R) = maximalIdeal R ∧
      ∃ (r : ℕ) (z : Fin r → AdicCompletion (maximalIdeal R) R), w184522 z ∧
        Associated (algebraMap R _ (algebraMap A R h)) (∏ i, z i)

structure w667230 (k : Type) [Field k] : Type 1 where
  X : Scheme.{0}
  toBase : X ⟶ Spec (CommRingCat.of k)
  [isIntegral : IsIntegral X]
  [isProper : IsProper toBase]
  dim : ℕ
  [smooth : SmoothOfRelativeDimension dim toBase]
  [algebra : Algebra k X.functionField]
  algebraMap_eq : algebraMap k X.functionField =
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ toBase.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom

attribute [instance] w667230.isIntegral w667230.isProper w667230.smooth w667230.algebra

namespace w667230
variable {k : Type} [Field k] (V : w667230 k)

abbrev K : Type := V.X.functionField

structure v294081 (F : Type) [Field F] [Algebra k F] where
  pt : V.X
  eval : V.X.presheaf.stalk pt →+* F
  isLocalHom : IsLocalHom eval
  eval_const : ∀ c a, algebraMap _ V.K a = algebraMap k V.K c → eval a = algebraMap k F c

variable {V}

def v294081.v080867 {F : Type} [Field F] [Algebra k F] (P : V.v294081 F) : V.K → F :=
  Function.extend (algebraMap (V.X.presheaf.stalk P.pt) V.K) P.eval 0

def w784698 (x : V.X) (f : V.K) : Prop := f ≠ 0 ∧ w078076 x f ∧ w078076 x f⁻¹

def w462873 (U : V.X.affineOpens) {s : ℕ} (t : Fin s → V.K) : Prop :=
  ∀ f, (∀ x ∈ U.1, w078076 x f) ↔ f ∈ Algebra.adjoin k (Set.range t)

def v633096 (z : Fin V.dim → V.K) : ⋀[V.K]^V.dim Ω[V.K⁄k] :=
  exteriorPower.ιMulti V.K V.dim fun i => KaehlerDifferential.D k V.K (z i)

def w303648 (x : V.X) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  ∃ (T : ℕ) (c : Fin T → V.K) (z : Fin T → Fin V.dim → V.K), (∀ a, w078076 x (c a)) ∧
    (∀ a i, w078076 x (z a i)) ∧ ω = ∑ a, c a • v633096 (z a)

variable (V) in
structure v211053 where
  eqn : V.X → V.K
  locally : ∀ x, ∃ U : V.X.Opens, x ∈ U ∧ ∀ y ∈ U, w784698 y (eqn x / eqn y)

namespace v211053
variable (D : V.v211053)

def w660656 (U : V.X.affineOpens) (f : V.K) : Prop := ∀ x ∈ U.1, w784698 x (f / D.eqn x)

def v843634 : Set V.X := {x | ¬ w784698 x (D.eqn x)}

def w884518 (m : ℕ) (f : V.K) : Prop := ∀ x, w078076 x (f * D.eqn x ^ m)

def w898903 : Prop :=
  ∃ c > (0 : ℝ), ∃ᶠ m : ℕ in atTop, c * m ^ V.dim ≤ finrank k (Submodule.span k {f | D.w884518 m f})

def w943873 (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  ω ≠ 0 ∧ ∀ x f, w303648 x (f • ω) ↔ w078076 x (f * D.eqn x)

def w487496 : Prop := ∃ ω, D.w943873 ω

def w417471 : Prop := ∀ x : V.X, IsClosed ({x} : Set V.X) →
  ∃ h : V.X.presheaf.stalk x, algebraMap _ V.K h = D.eqn x ∧ w204718 h
end v211053

variable (V) in
def w793149 : Type 1 := ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.v294081 F → w877358 F → ℝ

def v211053.w722998 (D : V.v211053) (l : V.w793149) : Prop :=
  ∀ x : V.X, ∃ (U : V.X.affineOpens) (f : V.K) (s : ℕ) (t : Fin s → V.K), x ∈ U.1 ∧ D.w660656 U f ∧
    w462873 U t ∧ ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F) (w : w877358 F),
      P.pt ∈ U.1 → P.pt ∉ D.v843634 → (∀ j, w.norm (P.v080867 (t j)) ≤ w.bound N) →
        |l F P w + Real.log (w.norm (P.v080867 f))| ≤ Real.log (w.bound N')

namespace w793149
variable (l : V.w793149) {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F)

def v319926 : ℝ := (∑ᶠ w, l F P w) / finrank k F

variable [NumberField k] (S : Finset (w877358 k))

def v231767 : ℝ := (∑ᶠ (w : w877358 F) (_ : ∃ v ∈ S, w.v367619 v), l F P w) / finrank k F

def w371612 : ℝ := (∑ᶠ (w : w877358 F) (_ : ∀ v ∈ S, ¬ w.v367619 v), min (l F P w) w.w370835) / finrank k F
end w793149

end w667230
end w439130.v875870
