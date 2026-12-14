import P.M56422
import P.M63128

open scoped NNReal
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

open Classical in
def w851963 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (n : ℕ) (ξ : w672285 W n) (κ : ℝ) (ζ : w745122 W n),
  w970193 ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : v608917 p)
    (a : σ × Fin n → ℝ≥0) (β : B) (j : Fin n) (θ : ℝ≥0) (c : w904492.w628217 (w904492.w143928.v254319 (w080701.w702044 p) p) W.M),
    w369767 (fun ω α => Z α ω) → w012146 w → Function.Injective (Sum.elim top bot) →
    (∀ β', w004246 (fun i => a (top β', i)) fun i => a (bot β', i)) →
    w718939 ξ κ Z w (top β) (bot β) (w646265 (top β) (bot β) j)
      (insert ((s.coeff 0 : w080701.w702044 p)) (Finset.univ.image fun v => ((N v : v608917 p).coeff 0 : w080701.w702044 p))) c →
    w253808 ξ κ Z w top bot N s a (θ • w646265 (top β) (bot β) j) (θ • c)

def w474559 : Prop := w221801 → w846465 → w700674 → w471886 → w851963 →
  w843187 → w933198 → w565755.w279704 → w849815

end w439130.w906888.w565755.w569116
