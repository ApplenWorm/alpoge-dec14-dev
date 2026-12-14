import P.M17540
import P.M35982

noncomputable section

open Polynomial Function

namespace w439130.w811478

open w439130.V.w052580

structure w356741 (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (d n : ℕ) (f : K[X]) : Prop where
  deg : f.natDegree = d
  period : minimalPeriod (fun z => f.eval z) 0 = n
  one : f.eval 0 = 1
  gen : IntermediateField.adjoin k (Set.range f.coeff) = ⊤
  dim : w502629 k K (d - 1)

def w909576 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (d n : ℕ) (f : K[X]),
  3 ≤ d → d + 2 ≤ n → w356741 k d n f → w776944 k K (d - 1)

def v801307 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (d n : ℕ) (f : K[X]),
  2 ≤ n → n ≤ d + 1 → w356741 k d n f →
    ∃ s : Fin (d - 1) → K, AlgebraicIndependent k s ∧ IntermediateField.adjoin k (Set.range s) = ⊤

def Exists : Prop := ∀ (k : Type) [Field k] [CharZero k] (d n : ℕ), 2 ≤ d → 2 ≤ n →
  ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (f : K[X]), w356741 k d n f

def w807813 : Prop := ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], 3 ≤ d →
  ∃ Ψ : MvPolynomial (Fin (d + 1)) F, Ψ ≠ 0 ∧ ∀ (f : F[X]) (x : F), f.natDegree = d →
    d + 2 ≤ minimalPeriod (fun z => f.eval z) x → MvPolynomial.eval (fun i : Fin (d + 1) => f.coeff i) Ψ = 0

def v527894 : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], 1 ≤ n → n ≤ d + 1 →
  ∀ Ψ : MvPolynomial (Fin (d + 1)) F, (∀ (f : F[X]) (x : F), f.natDegree = d →
    minimalPeriod (fun z => f.eval z) x = n → MvPolynomial.eval (fun i : Fin (d + 1) => f.coeff i) Ψ = 0) → 2 ≤ d → Ψ = 0

end w439130.w811478
