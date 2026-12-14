import P.M73633
import P.M01167

set_option autoImplicit false
namespace w399838.G
open w581521 w399838.U.v129527

theorem w754151 : w397094 := fun n L J _ J' m M R r θ' ζ k a b => by
  have h := w126603 L m
  obtain ⟨θ, p, q⟩ : ∃ θ, w333690 L (v202846 L J) (w293545 L J) (w499190 L J) θ M R ζ ∧
      w500268 L (v202846 L J) (w293545 L J) θ = w500268 L (v202846 L J') (w293545 L J') θ' := by
    rw [← h, ← w082110 L m, ← w085445 h]
    exact ⟨θ', (w482485 L).1 a, rfl⟩
  refine ⟨θ, (w482485 L).2 p, ?_⟩
  unfold w726491 Over w610521 at b ⊢
  rwa [show v439092 L J θ = v439092 L J' θ' from q, ← h, ← w085445 h, ← w844385 h]

end w399838.G
