import Mathlib

namespace w439130.w902588

open scoped Classical

class w030724 (k F : Type) [Field k] [Field F] [Algebra k F] : Prop where
  w026728 : IsAlgClosed k
  w734117 : CharZero k
  w059386 : ∃ x : F, Transcendental k x ∧ FiniteDimensional (IntermediateField.adjoin k {x}) F

structure w877358 (k F : Type) [Field k] [Field F] [Algebra k F] where
  R : ValuationSubring F
  w329091 : ∀ c : k, algebraMap k F c ∈ R
  ne_top : R ≠ ⊤

variable {k F : Type} [Field k] [Field F] [Algebra k F]

namespace w877358

variable (P : w877358 k F)

noncomputable def w600707 (a : F) : ℕ :=
  sSup {n : ℕ | ∃ h : a ∈ P.R, (⟨a, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n}

noncomputable def v121985 (a : F) : ℤ :=
  if a ∈ P.R then (P.w600707 a : ℤ) else -(P.w600707 a⁻¹ : ℤ)

def v494659 (n : ℤ) (a : F) : Prop := a = 0 ∨ n ≤ P.v121985 a

noncomputable def val (a : F) : k :=
  if h : ∃ c : k, P.v494659 1 (a - algebraMap k F c) then Classical.choose h else 0

noncomputable def v901826 : F :=
  if h : ∃ z : F, P.v121985 z = 1 then Classical.choose h else 0

noncomputable def v706487 (z f : F) : ℕ → F
  | 0 => f * z ^ (-(P.v121985 f))
  | n + 1 => (v706487 z f n - algebraMap k F (P.val (v706487 z f n))) / z

noncomputable def v010477 (z : F) (i : ℤ) (f : F) : k :=
  if i < P.v121985 f then 0 else P.val (P.v706487 z f (i - P.v121985 f).toNat)

noncomputable def v891008 (z f : F) : LaurentSeries k :=
  if h : (Function.support fun i => P.v010477 z i f).IsPWO then ⟨fun i => P.v010477 z i f, h⟩ else 0

end w877358

abbrev v211053 (k F : Type) [Field k] [Field F] [Algebra k F] := w877358 k F →₀ ℤ

namespace v211053

def v957260 (D : v211053 k F) : ℤ := D.sum fun _ n => n

noncomputable def v588356 (φ : w877358 k F → ℤ) : v211053 k F :=
  if h : (Function.support φ).Finite then Finsupp.ofSupportFinite φ h else 0

end v211053

noncomputable def v964276 (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (f : F) :
    v211053 k F :=
  v211053.v588356 fun P : w877358 k F => P.v121985 f

noncomputable def w169090 (k : Type) {F : Type} [Field k] [Field F] [Algebra k F] (E : v211053 k F) :
    Submodule k F :=
  Submodule.span k {f : F | ∀ P : w877358 k F, P.v494659 (-(E P)) f}

noncomputable def w139783 (k F : Type) [Field k] [Field F] [Algebra k F] :
    Submodule k (Ω[F⁄k]) :=
  Submodule.span k {ω | ∀ P : w877358 k F, ω ∈ AddSubmonoid.closure
      {η | ∃ r ∈ P.R, ∃ s ∈ P.R, η = r • KaehlerDifferential.D k F s}}

noncomputable def w236986 (k F : Type) [Field k] [Field F] [Algebra k F] : ℕ :=
  Module.finrank k (w139783 k F)

structure Frame (k F : Type) [Field k] [Field F] [Algebra k F] where
  x : F
  D : Derivation k F F
  hD : D x = 1

namespace Frame

variable (Φ : Frame k F)

noncomputable def K : v211053 k F :=
  v211053.v588356 fun P : w877358 k F => -(P.v121985 (Φ.D P.v901826))

noncomputable def R (n : ℤ) (E : v211053 k F) : Submodule k F :=
  w169090 k (n • Φ.K + E)

noncomputable def v163401 (P : w877358 k F) (f : F) : k :=
  P.v010477 P.v901826 (-1) (f / Φ.D P.v901826)

end Frame

section Ext

variable {E : Type} [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]

omit [Algebra k F] [IsScalarTower k F E] in
theorem v263973 [FiniteDimensional F E] (Q : w877358 k E) :
    Q.R.comap (algebraMap F E) ≠ ⊤ := by
  intro h
  apply Q.ne_top
  have hF : ∀ a : F, algebraMap F E a ∈ Q.R := fun a => by
    have : a ∈ Q.R.comap (algebraMap F E) := by rw [h]; exact ValuationSubring.mem_top a
    exact ValuationSubring.mem_comap.mp this
  let _ : Algebra F Q.R := ((algebraMap F E).codRestrict Q.R hF).toAlgebra
  have : IsScalarTower F Q.R E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [eq_top_iff]
  intro e _
  have hi : IsIntegral F e := Algebra.IsIntegral.isIntegral e
  have hi' : IsIntegral Q.R e := hi.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi'
  rw [← hy]
  exact y.2

def w877358.v746011 (F : Type) [Field F] [Algebra k F] [Algebra F E] [IsScalarTower k F E]
    [FiniteDimensional F E] (Q : w877358 k E) : w877358 k F where
  R := Q.R.comap (algebraMap F E)
  w329091 c := by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact Q.w329091 c
  ne_top := v263973 Q

noncomputable def w877358.w444202 (F : Type) [Field F] [Algebra k F] [Algebra F E] [IsScalarTower k F E]
    [FiniteDimensional F E] (Q : w877358 k E) : ℕ :=
  (Q.v121985 (algebraMap F E (Q.v746011 F).v901826)).toNat

end Ext

structure w205338 (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] where
  σ : F ≃+* F'
  τ : k ≃+* k
  comm : ∀ c : k, σ (algebraMap k F c) = algebraMap k F' (τ c)

def w877358.v412612 {F' : Type} [Field F'] [Algebra k F'] (φ : w205338 k F F') (P : w877358 k F) :
    w877358 k F' where
  R := P.R.comap φ.σ.symm.toRingHom
  w329091 c := by
    rw [ValuationSubring.mem_comap]
    have hc : φ.σ.symm (algebraMap k F' c) = algebraMap k F (φ.τ.symm c) := by
      apply φ.σ.injective
      rw [RingEquiv.apply_symm_apply, φ.comm, RingEquiv.apply_symm_apply]
    simpa [hc] using P.w329091 (φ.τ.symm c)
  ne_top h := P.ne_top <| by
    rw [eq_top_iff]
    intro a _
    have ha : φ.σ a ∈ P.R.comap φ.σ.symm.toRingHom := by rw [h]; exact ValuationSubring.mem_top _
    rw [ValuationSubring.mem_comap] at ha
    simpa using ha

end w439130.w902588
