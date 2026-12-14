module

public import P.M58662
public import P.M82919
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Analysis.Analytic.Order

@[expose] public section

namespace w920300.w842245

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

def w064071 (φ : (L ≃ₐ[K] L) → ℂ) (m : ℕ) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re → f s = Complex.exp (w258296 φ s) * (s - 1) ^ m

abbrev w432428 (G : Type) [Group G] : Type 1 :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V], Representation ℂ G V → ℕ

def w588024 {G : Type} [Group G] (N : w432428 G) : Prop :=
  (∀ (V V' : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V']
    [Module ℂ V'] [FiniteDimensional ℂ V'] (ρ : Representation ℂ G V)
    (ρ' : Representation ℂ G V'), Nonempty (ρ.Equiv ρ') → N V ρ = N V' ρ') ∧
  ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (ρ : Representation ℂ G V) (σ : Representation ℂ G W),
    N (V × W) (ρ.prod σ) = N V ρ + N W σ

def w121098 {G ι : Type} [Group G] {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
    (σ : ∀ i, Representation ℂ G (E i)) : Representation ℂ G (∀ i, E i) where
  toFun g := LinearMap.pi fun i => σ i g ∘ₗ LinearMap.proj i
  map_one' := LinearMap.ext fun x => funext fun i => by simp
  map_mul' g h := LinearMap.ext fun x => funext fun i => by simp [Module.End.mul_apply]

end

end w920300.w842245
