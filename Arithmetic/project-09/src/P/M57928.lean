import P.M06600
import P.M68327
import P.M87410

namespace w439130.w056610
def w723117 (g : ℕ) : ℕ := ack 12 (g + 5)
def w654156 (n : ℕ) : ℕ := n * v861911.v739766 w723117 n
def w847808 (n d : ℕ) : ℕ := n * v861911.lift w723117 (fun g d => w723117 (g + d)) n d
end w439130.w056610

noncomputable section
namespace w439130.w056610
open NumberField Height MvPolynomial Module w408040

def w783839 (c : ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) (𝒟 : Set ℕ) : Prop :=
  ∀ (n r : ℕ) (k ι : Type) [Field k] [NumberField k] [Fintype ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k)
    (g : MvPolynomial (Fin (r + 1)) k) (s : v329938 ρ), s.w504273 g → Fintype.card ι ≤ n → r + 1 ≤ n →
    (∀ i, ∃ δ ≤ n, (ρ i).IsHomogeneous δ) → 2 * s.m + s.M ≤ n →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F), finrank ℚ F ∈ 𝒟 →
      (∀ i, aeval z (ρ i) = 0) → aeval z g ≠ 0 →
        logHeight z ≤ A n * (finrank k F * (v861911.w913095 ρ + c * v861911.w913095 fun p : Fin s.N × Fin (r + 1) =>
          s.σ p.1 p.2) + finrank ℚ F) + B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def w325143 : Prop := ∀ w045661 𝒟 A B C,
  (v861911.w769028 w045661 𝒟 A B C → w783839 1 (fun n => n * A n) (fun n d => n * B n d) (fun n d => n * C n d) 𝒟) ∧
  (w886199.v475981 w045661 𝒟 A B C → w783839 0 (fun n => n * A n) (fun n d => n * B n d) (fun n d => n * C n d) 𝒟)
def w478256 : Prop := ∀ c A B C, w783839 c A B C Set.univ → w499660

def w274153 : Prop := Computable w654156 ∧ Computable₂ w847808 ∧
  w783839 1 w654156 w847808 w847808 Set.univ

theorem w685096 (of : w325143) (named : v861911.w451509) (bound : v861911.w990257)
    (h : w313156.w299671 w723117 fun g d => w723117 (g + d)) :
    w783839 1 w654156 w847808 w847808 Set.univ :=
  (of _ _ _ _ _).1 (named _ _ _ _ _ (bound _ _ h)).1

end w439130.w056610
