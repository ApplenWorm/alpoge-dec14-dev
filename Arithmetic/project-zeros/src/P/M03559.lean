module
public import P.M24467

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w495863

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

def w466676 {G : Type} {κ m : ℕ} (𝓔 : Finset (w536022 κ m → ℤ)) (N N₁ : ℕ) (γ : G → w799124 𝓔 N)
    (D : w049437 G κ m → ZMod N₁) : G → w799124 𝓔 N :=
  fun g => w137588 (γ g) fun β : w536022 κ m => D ((g, β.1), β.2)

end w495863

end w920300.v193216
