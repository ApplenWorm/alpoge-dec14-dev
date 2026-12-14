module

public import P.M51188

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w342532

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

theorem w044754 {w : w883580.w178017} {σ : Type} [Fintype σ] [DecidableEq σ] [IsEmpty σ] {Q q : σ → ℕ}
    [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)] (ξ : w889322 w (Box Q)) (y : w889322 w (Box q)) : Le w961946 ξ y 0 := by
  have hs : ∀ a b : Box Q, a = b := fun a b => funext fun α => isEmptyElim α
  refine ⟨fun d => ⟨fun a b _ => hs a b, fun a => ⟨a, hs _ _⟩⟩, fun A X _ => ?_⟩
  have hA : (fun o => w961946 (A o) (X o)) = A := funext fun o => hs _ _
  rw [hA, dist_self]

end w920300.w502244.w342532
