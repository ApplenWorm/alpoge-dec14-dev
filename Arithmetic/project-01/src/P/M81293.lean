import P.M76126
import P.M78242

theorem w217432.w001768 [Primcodable w217432.w340002] (add : Computable₂ fun a b : w217432.w340002 => a + b)
    (mul : Computable₂ fun a b : w217432.w340002 => a * b) : ∃ e, w217432.w052514 e := by
  have : w823596.w686899.w064767 := ⟨add, mul⟩
  obtain ⟨e, he⟩ := w823596.w455671 w823596.w597271 w823596.w779189
  exact ⟨e, w823596.w618655.w567113 (by first | exact he | exact ⟨add, mul, w823596.w779189, he⟩)⟩
