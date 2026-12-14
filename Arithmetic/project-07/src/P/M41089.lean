module
public import P.M01572
public import P.M66456

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061

def w770034 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y f : K) (D : Derivation F K K) (g : ℕ) (H : ℝ), w887255 P t y → D t = 1 → w027929 P g →
    v319926 P ≤ H → v208099 F t y g H f → ∀ m : ℕ,
      v208099 F t y (G g * (m + 1)) (G g * (m + 1) * (1 + H + Real.log (m + 1))) (D^[m] f)

def w668120 : Prop := w469656 → w770034 fun g => w627449^[4] (g + 1)

def w592669 : Prop := w668120 → w625030

def w870689 : Prop := w469656 → w668120 →
  w861429 → w625030

end w387988.w897473
