module

public import P.M42194

@[expose] public section

noncomputable section

namespace w920300.w196431

open w357961 w357961.w903466 w357961.w080701 w883580.Field w920300.w196431.v556251
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w056968 : w597149 L := by
  obtain ⟨c₀, hc₀, hS⟩ := w617210 (L := L)
  refine ⟨c₀, hc₀, fun h w809109 m0 hL => ⟨w590413 h.toExt, ?_⟩⟩
  intro p ι _ ℓ A R B ρ o E hA hρ ho ho' w775088 hpr hn hE hι hR hB w120795 w499485 w521152 w916902
  obtain ⟨U, hlen, hb⟩ := hS h w809109 m0 hL p ι ℓ A R B ρ o E hA hρ ho ho' w775088 hpr hn hE hι hR hB w120795 w499485
    w521152 w916902
  have w401770 : 0 < ρ := by linarith
  have hinv : ρ⁻¹ ≤ ρ / 2 := by
    rw [inv_le_iff_one_le_mul₀ w401770]
    nlinarith
  exact ⟨U.s.v963957, hlen, U.v255836 (by linarith) hn (ho'.trans hinv) hb⟩

end w920300.w196431
