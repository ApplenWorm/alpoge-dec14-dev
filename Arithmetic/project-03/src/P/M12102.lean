import P.M38924
import P.M55780

namespace w595962

open w242173.K Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

def v610481 (Ω : Matrix (Fin g) (Fin g) ℂ) : AddSubgroup (Fin g → ℂ) :=
  ((fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ)).mulVecLin.toAddMonoidHom.comp ((Int.castAddHom ℂ).compLeft _)).range

def w489685 (Λ Λ' : AddSubgroup (Fin g → ℂ)) : Prop :=
  ∃ T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), ∀ v, T v ∈ Λ' ↔ v ∈ Λ

structure w100347 (f : (Fin g → ℂ) → ι → ℂ) (Λ : AddSubgroup (Fin g → ℂ)) : Prop where
  differentiable : Differentiable ℂ f
  ne_zero : ∀ z, f z ≠ 0
  w808836 : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  fibre : ∀ z w, (∃ c : ℂ, f z = c • f w) ↔ z - w ∈ Λ
  compact : ∃ K, IsCompact K ∧ ∀ z, ∃ w ∈ K, z - w ∈ Λ

def w586307 (g : ℕ) : ℕ := 2 * ((4 ^ g + 1) * w748248 g 2).factorial

def w159591 (n : ℕ) (Λ : AddSubgroup (Fin g → ℂ)) : Prop := open w807688 NumberField in
  ∃ (K : w870640) (_ : NumberField K) (A : w589644 K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ w300491 A σ)
    (Ω N : Matrix (Fin (dim A)) (Fin (dim A)) ℂ) (h : dim A = g), (Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n) ∧
    (∀ (w : w793557 K) (E : v200799 w), n < E.p → w966096 A w) ∧ w236420 (U := U) t u ∧ w421579 Ω ∧ N.det ≠ 0 ∧
    (∀ z, u (N *ᵥ z) = 0 → z ∈ v610481 Ω) ∧ (∀ z ∈ v610481 Ω, n.factorial • u (N *ᵥ z) = 0) ∧ Λ = h ▸ u.ker

def w234970 : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∀ g ≤ n, ∃ S : Finset (AddSubgroup (Fin g → ℂ)),
  S.card ≤ B n ∧ ∀ Λ, w159591 n Λ → ∃ Λ' ∈ S, w489685 Λ Λ'

end w595962
