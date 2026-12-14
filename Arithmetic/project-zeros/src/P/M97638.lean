module

public import P.M55825
public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.FieldTheory.Separable
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace w920300.w949700

open scoped Classical

open Module

variable {H : Type} [Group H] [Fintype H] {W : Type} [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] (τ : Representation ℂ H W)

theorem w456369 (g : H) : Module.End.IsSemisimple (τ g) := by
  have hn : ((orderOf g : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (orderOf_pos g).ne'
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (1 : ℂ) hn one_ne_zero).squarefree ?_
  rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C, map_one, ← map_pow,
    pow_orderOf_eq_one, map_one, sub_self]

variable (A : Subgroup H)

noncomputable def w648953 (χ : A → ℂ) : Submodule ℂ W :=
  ⨅ a : A, Module.End.eigenspace (τ a) (χ a)

theorem w781321 {χ : A → ℂ} {v : W} : v ∈ w648953 τ A χ ↔ ∀ a : A, τ a v = χ a • v := by
  simp [w648953, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

theorem w333080 (χ : A → ℂ) :
    w648953 τ A χ = ⨅ a : A, Module.End.maxGenEigenspace (τ a) (χ a) :=
  iInf_congr fun a =>
    ((w456369 τ a).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace _).symm

variable {A}

theorem w983258 (w539986 : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (a b : A) :
    Commute (τ a) (τ b) := by
  show τ a * τ b = τ b * τ a
  rw [← map_mul, ← map_mul, w539986 _ a.2 _ b.2]

theorem w636462 (w539986 : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) : iSupIndep (w648953 τ A) := by
  rw [show w648953 τ A = fun χ => ⨅ a : A, Module.End.maxGenEigenspace (τ a) (χ a) from
    funext (w333080 τ A)]
  exact Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo (fun a : A => τ a)
    fun a b φ => Module.End.mapsTo_maxGenEigenspace_of_comm (w983258 τ w539986 b a) φ

theorem w998547 (w539986 : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) : ⨆ χ, w648953 τ A χ = ⊤ := by
  simp_rw [w333080]
  exact Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    (fun a : A => τ a) (fun a b _ => w983258 τ w539986 a b)
    fun a => Module.End.iSup_maxGenEigenspace_eq_top _

variable (hA : A.Normal)

def w487697 (g : H) (χ : A → ℂ) : A → ℂ :=
  fun a => χ ⟨g⁻¹ * a * g, hA.conj_mem' _ a.2 g⟩

theorem w644430 (χ : A → ℂ) : w487697 hA 1 χ = χ :=
  funext fun a => congrArg χ (Subtype.ext (by
    show (1 : H)⁻¹ * (a : H) * 1 = a
    group))

theorem w986445 (g h : H) (χ : A → ℂ) :
    w487697 hA (g * h) χ = w487697 hA g (w487697 hA h χ) :=
  funext fun a => congrArg χ (Subtype.ext (by
    show (g * h)⁻¹ * (a : H) * (g * h) = h⁻¹ * (g⁻¹ * a * g) * h
    group))

theorem w018624 (g : H) (χ : A → ℂ) :
    ∀ v ∈ w648953 τ A χ, τ g v ∈ w648953 τ A (w487697 hA g χ) := by
  intro v w573381
  rw [w781321] at w573381 ⊢
  intro a
  have h1 : τ (g⁻¹ * a * g) v = χ ⟨g⁻¹ * a * g, hA.conj_mem' _ a.2 g⟩ • v :=
    w573381 ⟨g⁻¹ * a * g, hA.conj_mem' _ a.2 g⟩
  have h2 : τ a (τ g v) = τ g (τ (g⁻¹ * a * g) v) := by
    show (τ a * τ g) v = (τ g * τ (g⁻¹ * a * g)) v
    rw [← map_mul, ← map_mul, show g * (g⁻¹ * (a : H) * g) = a * g by group]
  exact h2.trans ((congrArg (τ g) h1).trans (map_smul (τ g) _ v))

theorem w588216 (g : H) {χ : A → ℂ} (hχ : w648953 τ A χ ≠ ⊥) :
    w648953 τ A (w487697 hA g χ) ≠ ⊥ := by
  obtain ⟨v, w573381, w961853⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ
  refine (Submodule.ne_bot_iff _).mpr ⟨τ g v, w018624 τ hA g χ v w573381, fun h => w961853 ?_⟩
  have : τ g⁻¹ (τ g v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  rw [← this, h, map_zero]

noncomputable def v670625 : MulAction H {χ : A → ℂ // w648953 τ A χ ≠ ⊥} where
  smul g χ := ⟨w487697 hA g χ.1, w588216 τ hA g χ.2⟩
  one_smul χ := Subtype.ext (w644430 hA χ.1)
  mul_smul g h χ := Subtype.ext (w986445 hA g h χ.1)

end w920300.w949700
