module
public import Mathlib

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace w439130.w250134

structure Frame (F K : Type) [Field F] [Field K] [Algebra F K] where
  T : K
  μ : K
  transcendental : Transcendental F T
  finite : FiniteDimensional F⟮T⟯ K
  w559037 : μ ≠ 0

namespace Frame

variable {F K : Type} [Field F] [Field K] [Algebra F K] (η : Frame F K)

instance : FiniteDimensional F⟮η.T⟯ K := η.finite

def v838020 : ℕ := finrank F⟮η.T⟯ K

def triv (k : ℕ) : K →ₗ[F] K := LinearMap.mulRight F (η.μ ^ k)

def v024771 (u : K) : Prop := IsIntegral (Algebra.adjoin F {η.T}) u

def v702672 (D : ℕ) (u : K) : Prop :=
  η.v024771 u ∧ IsIntegral (Algebra.adjoin F {η.T⁻¹}) (u / η.T ^ D)

def v324270 (r : F⟮η.T⟯) : F[X] := Function.invFun (aeval (R := F) (AdjoinSimple.gen F η.T)) r

def w021049 (u : K) : F[X] := η.v324270 (Algebra.trace F⟮η.T⟯ K u)

def v167555 (u : K) : F[X][Y] :=
  ∑ j ∈ Finset.range (η.v838020 + 1), monomial j (η.v324270 ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j))

@[simp] theorem w898769 (k : ℕ) (s : K) : η.triv k s = s * η.μ ^ k := rfl

theorem w571364 (k j : ℕ) (s t : K) : η.triv (k + j) (s * t) = η.triv k s * η.triv j t := by
  simp only [w898769, pow_add]; ring

theorem w345586 (k : ℕ) : Function.Injective (η.triv k) :=
  mul_left_injective₀ (pow_ne_zero k η.w559037)

theorem v065462 : 0 < η.v838020 := finrank_pos

end Frame

end w439130.w250134
