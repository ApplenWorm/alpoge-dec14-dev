module
public import P.M26888

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w696642
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w917645 {κ : Type} [DecidableEq κ] (S : Finset κ) (N N' : κ → ℕ) (α : κ) : ℕ :=
  if α ∈ S then N' α else N α

instance w917645.w509159 {κ : Type} [DecidableEq κ] (S : Finset κ) (N N' : κ → ℕ) [∀ α, NeZero (N α)]
    [∀ α, NeZero (N' α)] (α : κ) : NeZero (w917645 S N N' α) :=
  ⟨by unfold w917645; split_ifs <;> exact NeZero.ne _⟩

def w640443 (w : w178017 L) {κ : Type} [DecidableEq κ] (S : Finset κ) {N N' : κ → ℕ}
    (Y : ∀ α, w131897 → w778835 w.D (N α)) (Y' : ∀ α, w131897 → w778835 w.D (N' α)) :
    ∀ α, w131897 → w778835 w.D (w917645 S N N' α) :=
  fun α => if h : α ∈ S then cast (by simp [w917645, h]) (Y' α) else cast (by simp [w917645, h]) (Y α)

def w993869 (w : w178017 L) {κ ν : Type} {w340002 : ν → ℕ} (X : ∀ γ, w131897 → w778835 w.D (w340002 γ)) (pos : κ → ν) {ω : ℕ}
    (W : κ → w131897 → w778835 w.D ω) (α : κ) : w131897 → w778835 w.D (w340002 (pos α)) :=
  w.w425505 1 (X (pos α)) fun o => -w.w623945 1 (W α) o

end w883580.Field.v690086.w993584.w696642
