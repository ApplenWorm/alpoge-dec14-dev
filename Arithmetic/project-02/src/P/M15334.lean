import P.M40294
import P.M91594

noncomputable section

namespace w439130.w705092.w374723
open NumberField Height Module w439130.V w439130.V.w618655 v746865

variable (G G' : ℕ → ℕ)

def w704644 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop := ∀ (g d : ℕ) (X : w931289 d), X.w889322 g X.y →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (d + 2) → F), Function.Injective y → w440010 X.y y →
    w536890 (e g (finrank ℚ F)) (y ∘ X.T) ∨ (1 - 2 / (g + 1)) * (logHeight y / finrank ℚ F) ≤
      w563039 (w079489 y) / finrank ℚ F + err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def w016275 : Prop := w704644 (fun g r => G (g + r)) fun g r L => L / r + G (g + r)

def w011424 : Prop := w704644 (fun g _ => G g) fun g r L => G g * (L / r + (1 + Real.log r) ^ G g)

def v633830 : Prop := ∀ (g d : ℕ) (F : Type) [Field F] [CharZero F] (y : Fin (d + 2) → F), d + 2 ≤ g →
  Function.Injective y → y 0 = 0 → y 1 = 1 → ∃ (s : ℕ) (X : w931289 d), g ≤ s ∧ G^[9] s ≤ G' g ∧ X.w889322 s X.y ∧
    w440010 X.y y ∧ ¬ w536890 (G^[9] s) (y ∘ X.T)

def w377882 : Prop := ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (y : Fin d → F), Function.Injective y →
  w266979 y = 0 ∨ ∃ (d' : ℕ) (y' : Fin (d' + 2) → F), d = d' + 2 ∧ Function.Injective y' ∧ y' 0 = 0 ∧ y' 1 = 1 ∧
    w079489 y' = w079489 y ∧ w266979 y ≤ logHeight y' + finrank ℚ F

def w631774 : Prop := w728494 → w955944 → w850248.w248227 → w850248.w469660 →
  ∀ G, w767388 G → v074912.v602443 G → v633830 G (w126701 G)
def w739491 : Prop := w920195 → w377882 → ∀ G G₁ G', w767388 G → Lift G₁ G' → v633830 G G₁ →
  w016275 G → v534810 w714344 G'
def w378288 : Prop := w920195 → w377882 → ∀ G G₁ G', w767388 G → Lift G₁ G' → v633830 G G₁ →
  w011424 G → v534810 (fun d _ => w443868 d) G'

end w439130.w705092.w374723
