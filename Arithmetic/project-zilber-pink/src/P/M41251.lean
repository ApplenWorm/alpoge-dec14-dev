module
public import P.M63944
public import P.M98836

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w973670
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584 w883580.Field.v690086.w993584.w696642

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w514891 {D : Type} [Fintype D] {a b : ℕ} (hab : a = b) (h : (w131897 → w778835 D a) = (w131897 → w778835 D b))
    (f : w131897 → w778835 D a) (o : w131897) : cast h f o = cast (congrArg (w778835 D) hab) (f o) := by
  subst hab; rfl

def w765447 {D : Type} {κ : Type} [DecidableEq κ] (S : Finset κ) (N N' : κ → ℕ) :
    (∀ α, w778835 D (w917645 S N N' α)) ≃ ((a : {α // α ∈ S}) → w778835 D (N' a)) × ((a : {α // α ∉ S}) → w778835 D (N a)) where
  toFun f := (fun a => cast (by simp [w917645, a.2]) (f a), fun a => cast (by simp [w917645, a.2]) (f a))
  invFun p α := if h : α ∈ S then cast (by simp [w917645, h]) (p.1 ⟨α, h⟩) else cast (by simp [w917645, h]) (p.2 ⟨α, h⟩)
  left_inv f := by
    funext α
    by_cases h : α ∈ S <;> simp [h, cast_cast]
  right_inv p := by
    rcases p with ⟨p₁, p₂⟩
    refine Prod.ext ?_ ?_
    · funext a; simp [a.2, cast_cast]
    · funext a; simp [a.2, cast_cast]

theorem w208099 (w : w178017 L) {κ : Type} [DecidableEq κ] (S : Finset κ) {N N' : κ → ℕ}
    (Y : ∀ α, w131897 → w778835 w.D (N α)) (Y' : ∀ α, w131897 → w778835 w.D (N' α)) :
    (fun o α => w640443 w S Y Y' α o) =
      fun o => (w765447 S N N').symm ((fun (a : {α // α ∈ S}) => Y' a o), fun (a : {α // α ∉ S}) => Y a o) := by
  funext o α
  by_cases h : α ∈ S
  · simp only [w640443, h, dif_pos, w765447, Equiv.coe_fn_symm_mk]
    exact w514891 (by simp [w917645, h]) _ _ _
  · simp only [w640443, h, dif_neg, not_false_eq_true, w765447, Equiv.coe_fn_symm_mk]
    exact w514891 (by simp [w917645, h]) _ _ _

theorem w821906 (w : w178017 L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : Finset κ) {N N' : κ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (N' α)] (Y : ∀ α, w131897 → w778835 w.D (N α)) (Y' : ∀ α, w131897 → w778835 w.D (N' α))
    {Θ : Type} [Fintype Θ] (V : w131897 → Θ)
    (h : w369767 (v908891 (v908891 (fun o (a : {α // α ∈ S}) => Y' a o) (fun o (a : {α // α ∉ S}) => Y a o)) V)) :
    w369767 (v908891 (fun o α => w640443 w S Y Y' α o) V) := by
  have h' := w063112.w523873 h ((w765447 S N N').symm.prodCongr (Equiv.refl Θ))
  rw [w208099 w S Y Y']
  exact h'

theorem w104473 (w : w178017 L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : Finset κ) {N N' : κ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (N' α)] (Y : ∀ α, w131897 → w778835 w.D (N α)) (Y' : ∀ α, w131897 → w778835 w.D (N' α))
    (h : w369767 (v908891 (fun o (a : {α // α ∈ S}) => Y' a o) (fun o (a : {α // α ∉ S}) => Y a o))) :
    w369767 (fun o α => w640443 w S Y Y' α o) := by
  have h' := w063112.w523873 h (w765447 S N N').symm
  rw [w208099 w S Y Y']
  exact h'

end w883580.Field.v690086.w993584.w973670
