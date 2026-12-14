import P.M82140
import P.M70499
import P.M18326
import P.M21240
import P.M63012
import P.M71654

namespace w403962.w785832

open w357961 w357961.w560388.w846893 MvPolynomial

theorem v209279 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type)
    [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) : w759676.w111525 p K n den num := by
  intro c t hn ht hden hnum w640775
  exact ⟨w967481 p K n den num t, fun N A => w883836 den num t N A,
    w610506 den num hn ht,
    fun τ t₀ γ A h0 hτ hA => w578229 den num hn hden hnum h0 hτ hA,
    fun b A hb hA hV => w144678 den num hn ht hden hnum w640775 hb hA hV⟩

theorem w564485 : w759676.w025335 := fun p _ K _ _ n =>
  ⟨fun α β _ _ den num => v209279 p K n α β den num, w766870 p K n, w399236 p K n,
    w572395 p K n, clear p K n⟩

end w403962.w785832
