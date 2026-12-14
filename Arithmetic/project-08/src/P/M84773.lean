module
public import P.M18303
public import P.M96168
public import P.M52733

@[expose] public section

noncomputable section
namespace w439130.w843312
open Polynomial IntermediateField w439130.V
open w387988.w897473 (w030724)

def w176796 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], w030724 k K →
  ∀ (D : Derivation k K K) (t : K), D t = 1 → ∀ (A : Type) [Fintype A] (s : A → K), (∀ a, v024771 k t (s a)) →
    ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → ∃ u ∈ V, u⁻¹ ∈ V ∧ D u ≠ 0 ∧
      (∀ a, s a / D u ∈ V) ∧ ∀ a b, (s a * D (s b) - s b * D (s a)) / D u ^ 3 ∈ V

def w464138 : Prop := ∀ (k K U : Type) [Field k] [Field K] [Algebra k K] (Y : U → Finset K),
  (∀ u, ∀ y ∈ Y u, y ≠ 0) → (∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → ∃ u, ∀ y ∈ Y u, y ∈ V) →
    ∃ Ξ : Finset U, ∀ φ : Ξ → K, (∀ u : Ξ, φ u ∈ Y u.1) →
      ∃ P : MvPolynomial Ξ k, MvPolynomial.constantCoeff P = 0 ∧ MvPolynomial.aeval (fun u : Ξ => (φ u)⁻¹) P = 1

def w952267 : Prop := w176796 → w464138 → v748001

def w886786 : Prop := w790076 → w477040 → w867230 → w498825 → w176796

end w439130.w843312
