import P.M74411
import Mathlib

section

noncomputable section
namespace w439130.V.v665907
open NumberField Height Module w351061 MvPolynomial

structure v249888 (P : Pair) : Type 1 where
  B : Type
  [fintype : Fintype B]
  u : B → Fin P.n → P.K
  ne_zero : ∀ β i, u β i ≠ 0
  w258796 : ∀ β, P.w965591 (u β) ≠ 0

attribute [instance] v249888.fintype

def v563462 (P : Pair) {F : Type} [Field F] [NumberField F] (z : v294081 P.K F) : ℝ :=
  logHeight (fun i => z.val (P.x i)) / finrank ℚ F

def w793808 {γ σ L : Type} [CommRing L] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ))
    (h : MvPolynomial (γ ⊕ σ) ℤ)
    (c : γ → L) (v : σ → L) : Prop :=
  (∀ f ∈ I, aeval (Sum.elim c v) f = 0) ∧ aeval (Sum.elim c v) h ≠ 0

def w387040 {γ σ : Type} (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (h : MvPolynomial (γ ⊕ σ) ℤ)
    (s : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (c : γ → L) (v : σ → L), w793808 I h c v →
    ∀ T : Fin s → σ, ¬ AlgebraicIndependent (IntermediateField.adjoin ℚ (Set.range c)) (v ∘ T)

def w685947 {γ σ K : Type} [CommRing K] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (e : σ → K) : Prop :=
  ∀ f : MvPolynomial σ ℤ, rename Sum.inr f ∈ I ↔ aeval e f = 0

namespace v249888
variable {P : Pair} (𝒰 : v249888 P)

abbrev v185394 : Type := Fin (P.M + 1) ⊕ (𝒰.B × Fin P.n) ⊕ 𝒰.B

def gen : 𝒰.v185394 → P.K := Sum.elim P.x (Sum.elim (fun q => 𝒰.u q.1 q.2) fun β =>
    P.w965591 (𝒰.u β))

end v249888

end w439130.V.v665907

end

end

section

noncomputable section
namespace w439130.V.v665907
open NumberField Height Module w351061

variable {F : Type} [Field F] [NumberField F]

theorem w111065 (ψ : F) (hψ : ψ ≠ 0) (S : Finset (FinitePlace F))
    (hS : ∀ w : FinitePlace F, w ∉ S → w ψ = 1) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ψ) + ∑ w ∈ S, Real.log (w ψ) = 0 := by
  have w573381 : ∀ v : InfinitePlace F, 0 < v ψ := fun v => v.1.pos hψ
  have hw : ∀ w : FinitePlace F, 0 < w ψ := fun w => w.1.pos hψ
  have hfin : ∏ᶠ w : FinitePlace F, w ψ = ∏ w ∈ S, w ψ := by
    apply finprod_eq_prod_of_mulSupport_subset
    intro w hw'
    by_contra h
    exact hw' (hS w h)
  have w728137 := NumberField.prod_abs_eq_one hψ
  rw [hfin] at w728137
  have h := congrArg Real.log w728137
  rw [Real.log_one, Real.log_mul (Finset.prod_pos fun v _ => pow_pos (w573381 v) _).ne'
    (Finset.prod_pos fun w _ => hw w).ne', Real.log_prod, Real.log_prod] at h
  · simpa only [Real.log_pow] using h
  · intro w _
    exact (hw w).ne'
  · intro v _
    exact (pow_pos (w573381 v) _).ne'

end w439130.V.v665907

end

end
