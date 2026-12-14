import P.M88393
import P.M50171
import P.M50577
import P.M25581

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
variable [w439130.w181769.v080436]
open w903466
variable {A : v746865} (d : v622112 A) (n C₀ : ℕ)
def _root_.w439130.w181769.w647204 (j a c : ℕ) : Prop :=
  ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (𝒮 : w439130.w181769.w889322 A n C₀ s) (V : w131897 → ℤ), w323743 s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.v115716 n C₀ (ex n j)) →
  ∃ y, IsRat d y ((w439130.w181769.v594492 s) + 1) (s.lam ^ c) ∧
      w439130.w181769.w076961 𝒮 ((w439130.w181769.w485201 s) a) ((w439130.w181769.w485201 s) a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
variable (n C₀)
variable {n C₀}
def _root_.w439130.w181769.w978549 {s : Sc} (𝒮 : w439130.w181769.w889322 A n C₀ s)
    (x : ∀ p : w353565 C₀ s.J, (w131897 → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F)
    (z ε D : ℝ) : Prop :=
  ∀ L, v322820 s.J z L → ∃ y, IsRat d y ((w439130.w181769.v594492 s) + 1) D ∧ w439130.w181769.w076961 𝒮 ε ε y x L
def _root_.w439130.w181769.v739766 (s : Sc) : ℝ :=
  (1 + 3 / √(w439130.w181769.v594492 s)) * lo (w439130.w181769.v066965 s) s.lam * v489123 (w439130.w181769.v066965 s)
variable (n C₀)
def _root_.w439130.w181769.w018435 (C₁ : ℝ) (j a c : ℕ) : Prop :=
  ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (𝒮 : w439130.w181769.w889322 A n C₀ s) (z : ℝ), 10 * s.w637976 n C₀ ≤ z →
  z ≤ C₁ * s.J → w439130.w181769.w978549 d 𝒮 (fun p => (𝒮 p).T.G j) z ((w439130.w181769.w485201 s) a)
      ((w439130.w181769.v739766 s) * j * z + s.lam ^ c)
end w357961.w080701
