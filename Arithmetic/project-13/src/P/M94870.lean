import P.M19029
import P.M36356

section

noncomputable section
namespace w439130.V.w214750
open w351061 NumberField MvPolynomial Module Matrix w439130.V.w618655 w439130.V.w618655.Field w439130.V.w564828
open w439130.V.w564828.v131027 (v485645)
open Fintype (card)

def v547350 {K F : Type} [Field K] [Field F] (z : v294081 K F) : Prop :=
  ∀ f ∈ z.A, z.val f ≠ 0 → f⁻¹ ∈ z.A

structure w289150 : Type 1 extends v386368 where
  γ : Type
  ι : Type
  [w671907 : Fintype γ]
  [w876142 : Fintype ι]
  c : γ → K
  w : ι → K
  m : ℕ
  j : Fin m → γ
  z : v294081 K ℚ
  isLocal : v547350 z
  mem : (∀ k, c k ∈ z.A) ∧ (∀ l, w l ∈ z.A) ∧ ∀ i, T i ∈ z.A

attribute [instance] w289150.w671907 w289150.w876142

namespace w289150
variable (X : w289150)

def y : Fin X.m ⊕ Fin X.s → X.K := Sum.elim (X.c ∘ X.j) X.T

def v074912 (g : ℕ) : Prop := v686540 g X.tov386368 X.y X.c X.w

def row {κ : Type} (v : κ → Derivation ℚ X.K X.K) (f : X.K) : κ → ℚ := fun a => X.z.val (v a f / f)

end w289150

variable (G G' : ℕ → ℕ)

end w439130.V.w214750

end

end

section

noncomputable section
namespace w439130.V.w214750.v126221
open w351061 NumberField MvPolynomial w439130.V.w618655
open Fintype (card)
variable (G G' : ℕ → ℕ)

def subst {π ι F : Type} [CommRing F] (p : π → F) (f : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι F :=
  aeval (Sum.elim (fun k => C (p k)) X) f

def w030355 : Prop := ∀ (K F π ι : Type) [Field K] [CharZero K] [Field F] [CharZero F]
    [Fintype ι] (z : v294081 K F)
  (p : π → K) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F), (∀ k, p k ∈ z.A) →
  Subfield.closure (z.A : Set K) = ⊤ → w991101 T (fun i => subst (z.val ∘ p) (ρ i)) x →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (x' : ι → K') (z' : v294081 K' F), v547350 z' ∧
      (∀ f ∈ z.A, algebraMap K K' f ∈ z'.A ∧ z'.val (algebraMap K K' f) = z.val f) ∧
      (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = x i) ∧
          (∀ i ∉ T, aeval (Sum.elim (algebraMap K K' ∘ p) x') (ρ i) = 0) ∧
      (AlgebraicIndependent K fun t : T => x' t) ∧ IntermediateField.adjoin K (Set.range x') = ⊤

end w439130.V.w214750.v126221

end

end
