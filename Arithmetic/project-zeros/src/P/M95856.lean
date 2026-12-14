module

public import P.M80458

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : w541013 L)

def v911147 (σ : ℕ → ℝ) (r : ℕ) {q : ℕ} (X : w131897 → w778835 E.w.D q) : E.w.W.M.F :=
  w381257 (Finset.range r) fun j => (σ j - σ (j + 1)).toNNReal • w851296 E.w.W (E.v163401 (j + 1) X)

def w450967 (m r q : ℕ) : Prop :=
  E.sc.Y ^ m * (E.Υ : ℝ) ^ 4 ≤ q ∧ E.P ^ r * E.Υ ^ 4 ≤ q ∧ (q * E.Υ ≤ E.top ∨ q = E.top)

open Classical in
def w637528 (τ : L ≃ₐ[ℚ] L) (i f : ℕ) : w263970 L := fun τ' j => if τ' = τ ∧ j = i then f else 0

open Classical in
def w807316 (σ : ℕ → ℝ) (r : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) : w556548 L :=
  fun τ j k => if (τ, j) = V ∧ k < r then (σ k / (E.A : ℝ)).toNNReal else 0

open Classical in
def w409180 (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) (r : ℕ) : w556548 L :=
  fun τ j k => if j < E.w646443 ∧ E.w889942 (τ, j) = (τ, j) ∧ k < r then (σ (τ, j) k / (E.A : ℝ)).toNNReal else 0

end w920300.w541013

end
