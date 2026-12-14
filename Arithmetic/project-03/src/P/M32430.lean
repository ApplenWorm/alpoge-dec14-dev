module
public import P.M09629

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial w439130.V w439130.V.w618655 w351061

def w655569 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : v354052 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (O : v566686 F K), v686540 𝓑 P₀ y g H →
    w712604 𝓑 y H O → ∀ l (k : ℕ), ht (v080867 O (𝓑.D^[k] (𝓑.dual l)) / k.factorial) ≤ G (g + k) * (1 + H)

def w382787 : Prop := w189488 → ∀ G G' : ℕ → ℕ, Lift G G' → w592678 G → w655569 G'

def w696252 : Prop := w189488 → ∀ G G' : ℕ → ℕ, Lift G G' → w592678 G → w655569 G →
  w392611 G'

end w387988.w897473
