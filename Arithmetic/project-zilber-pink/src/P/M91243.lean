module
public import P.M97464
public import P.M25350
public import P.M47972

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w440013 {g : w566519} {ν : Type} (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (x y : ν) (τ : L ≃ₐ[ℚ] L)
    (lo hi : ℝ) : Prop :=
  ∃ A B : (L ≃ₐ[ℚ] L) → v088177 g, (∀ τ', a (x, τ') = (A τ').w321324) ∧ (∀ τ', a (y, τ') = (B τ').w321324) ∧
    (∀ τ', τ' ≠ τ → B τ' = A τ') ∧ (∀ i, (A τ).φ i = 1) ∧ w014325 (A τ) (B τ) lo hi

def w349882 (w : w178017 L) (p : v921748 L) {κ ν : Type} [Fintype κ] {w340002 : ν → ℕ} (X : ∀ γ, w131897 → w778835 w.D (w340002 γ))
    (pos : κ → ν) (s : κ → ℝ≥0) : (w.v485645 p).T.tow738040.X :=
  (w.v485645 p).v885041 (w392675 w.W (fun α => w487558 p (X (pos α))) s)

def w233149 (w : w178017 L) (p : v921748 L) {κ ν : Type} [Fintype κ] {w340002 : ν → ℕ} (X : ∀ γ, w131897 → w778835 w.D (w340002 γ))
    (pos : κ → ν) (t : κ → ℝ≥0) : (w.A.res p.1.P).M.F :=
  w392675 (w.A.res p.1.P) (fun α => w487558 p (X (pos α))) t

open Classical in
def w367733 (w : w178017 L) {κ ν : Type} {w340002 : ν → ℕ} (X : ∀ γ, w131897 → w778835 w.D (w340002 γ)) (pos : κ → ν) {ω : ℕ}
    (W : κ → w131897 → w778835 w.D ω) : ∀ γ, w131897 → w778835 w.D (w340002 γ) :=
  fun γ => if h : ∃ α, pos α = γ then w.w425505 1 (X γ) (w.w623945 1 (W h.choose)) else X γ

end w883580.Field.v690086.w993584
