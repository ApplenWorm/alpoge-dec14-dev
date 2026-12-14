module
public import P.M28274
public import P.M11483
public import P.M47972

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace w883580.Field.v690086.w761649
open w357961 w357961.w080701 w903466 w883580.Field

def w094845 {κ : Type} {Γ Θ : κ → Type} (E : ∀ α, w131897 → Γ α) (V : ∀ α, w131897 → Θ α) :
    ∀ j : κ ⊕ κ, w131897 → Sum.elim Γ Θ j
  | .inl α => E α
  | .inr α => V α

theorem w926259 {Γ₁ : Type} {W₁ : w131897 → Γ₁} {κ : Type} [Fintype κ] [DecidableEq κ] {Θ : κ → Type}
    [∀ α, Fintype (Θ α)] {V : ∀ α, w131897 → Θ α} (hV : w369767 fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Γ : κ → Type} {E : ∀ α, w131897 → Γ α} (hE : ∀ α, w704569 (E α) W₁)
    (w952469 : w380137 E) : w380137 (w094845 E V) := by
  obtain ⟨w406998, -⟩ := w834876.mp hV
  have w601425 : Indep (fun o α => V α o) (fun o α => E α o) :=
    hVW.mono (fun _ _ h => h) (fun ω ω' h => funext fun α => hE α ω ω' h)
  refine ⟨fun j => ?_, fun c => ?_⟩
  · cases j with
    | inl α => exact w952469.1 α
    | inr α => exact (w406998 α).1
  · have w000881 : (fun ω => ∀ j, w094845 E V j ω = c j) = fun ω =>
        (fun α => V α ω) = (fun α => c (.inr α)) ∧ (fun α => E α ω) = (fun α => c (.inl α)) := by
      funext ω
      apply propext
      constructor
      · intro h
        exact ⟨funext fun α => h (.inr α), funext fun α => h (.inl α)⟩
      · rintro ⟨h1, h2⟩ j
        cases j with
        | inl α => exact congrFun h2 α
        | inr α => exact congrFun h1 α
    have w655835 : v780494 (fun ω => (fun α => E α ω) = (fun α => c (.inl α))) =
        ∏ α, v780494 (fun ω => E α ω = c (.inl α)) := by
      rw [← w952469.2 (fun α => c (.inl α))]
      congr 1
      funext ω
      exact propext funext_iff
    have w534393 : v780494 (fun ω => (fun α => V α ω) = (fun α => c (.inr α))) =
        ∏ α, v780494 (fun ω => V α ω = c (.inr α)) := by
      have w313712 : ∀ α, v780494 (fun ω => V α ω = c (.inr α)) = 1 / Fintype.card (Θ α) :=
        fun α => (w406998 α).2 (c (.inr α))
      rw [hV.2 (fun α => c (.inr α)), Finset.prod_congr rfl fun α _ => w313712 α, Fintype.card_pi]
      simp only [one_div, Nat.cast_prod, Finset.prod_inv_distrib]
    show v780494 (fun ω => ∀ j, w094845 E V j ω = c j) = ∏ j, v780494 (fun ω => w094845 E V j ω = c j)
    rw [w000881, w601425.2.2 (fun α => c (.inr α)) (fun α => c (.inl α)), Fintype.prod_sum_type, w534393, w655835, mul_comm]
    rfl

end w883580.Field.v690086.w761649
