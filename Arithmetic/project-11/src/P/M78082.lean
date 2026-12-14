import P.M74735
import P.M25581
import P.M50171
import P.M59837
import P.M86183
import P.M13863
import P.M45441

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.v645675
variable [w439130.w181769.v080436]
open w903466
variable {A : v746865} {d : v622112 A} {C : ℝ} {n C₀ : ℕ}
structure _root_.w439130.w181769.v232698 (d : v622112 A) {s : Sc} (𝒮 : w439130.w181769.w889322 A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ) where
  X : w131897 → ℤ
  Y : w131897 → ℤ
  w015129 : Loc X
  w442218 : Loc Y
  y₁ : A.M.F
  y₂ : A.M.F
  w211068 : IsRat d y₁ ((w439130.w181769.v594492 s) + 1) D₁
  w402857 : IsRat d y₂ ((w439130.w181769.v594492 s) + 1) D₂
  w135209 : w439130.w181769.w076961 𝒮 ε₁ ε₁ y₁ (fun p => (𝒮 p).T.w950745 j α) X
  lift₂ : w439130.w181769.w076961 𝒮 ε₂ ε₂ y₂ (fun p => (𝒮 p).T.G j) Y
  g : Fin k → w328301
  E₁ : ∀ p : w353565 C₀ s.J, w131897 → ZMod ((p.1 : ℕ) ^ n)
  E₂ : ∀ p : w353565 C₀ s.J, w131897 → ZMod ((p.1 : ℕ) ^ n)
  w405995 : ∀ p, w369767 (v908891 (E₁ p) (E₂ p))
  hat : ∀ p v, w648824 s (v642264 (E₁ p) (E₂ p) (v272779 k v)) (w205776 (g v) X) ∧ w648824 s (E₂ p) (w205776 (g v) Y)
abbrev _root_.w439130.w181769.v232698.x {s : Sc} {𝒮 : w439130.w181769.w889322 A n C₀ s} {j k α ε₁ ε₂ D₁ D₂} (U : w439130.w181769.v232698 d 𝒮 j k α ε₁ ε₂ D₁ D₂) (p : w353565 C₀ s.J)
    (v : Fin k) : (𝒮 p).W.M.F := w501155 (𝒮 p).T j α (v642264 (U.E₁ p) (U.E₂ p) (v272779 k v)) (U.E₂ p)
variable (hA : w339979 d C) (h₀ : 10 ≤ C₀)
include hA h₀
end w357961.w080701.v645675
