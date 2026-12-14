import P.M58304
import P.M20259
set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def w296383 : Prop := ∀ (g c₀ : ℕ) (d : Type) [Fintype d], ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → c₀ ≤ R₀ → Fintype.card d ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 12 R₀ ∧
  ∀ (e : Type) [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (w052118 (g + g) (Option d) e)) (Γ : Subgroup (w467740 (g + g)))
  (ρ : Bool → Γ →* w467740 g), 2 ≤ X → v074912 X h → MvPolynomial.X none ∣ h → w925139 (w965520 h) S Γ → w539166 S → IsConnected S →
  w036615 S Γ ρ → (∀ γ ∈ Γ, w217070 4 γ.1 1) → w080832 X S Γ → w864335 c₀ X S →
  ∃ r y n β w443008 T, w482298 (w965520 h) S Γ ρ X r y n β w443008 T ∧
    ∀ s ∈ S, ∀ (𝔥 : Lie g) (N : ℕ) (v : w662671 g ℤ) (K : ℕ) (κ : Fin n → w467740 g),
      w261936 𝔥 (sym (w701003 false s.2.1)) → v547096 𝔥 N v → (N : ℝ) ≤ Real.exp X →
      v721114 (sym (w701003 false s.2.1)) (X ^ c) ∨ ∃ w219439 : ℕ, 0 < w219439 ∧ (w219439 : ℝ) ≤ Real.exp ((X + K) ^ c) ∧
        ∀ l : ℕ, l.Prime → ¬ l ∣ w219439 → ∀ i,
          ((∃ b, w977758 (fun u => w701003 false (β i u).1) b ∧ w977758 (fun u => w701003 true (β i u).1) (w177209 (κ i) b)) →
            w701003 true s.2.1 ≠ w177209 (κ i) (w701003 false s.2.1) → ∀ v' : w662671 g ℤ, w046834 K c fun γ : Γ =>
              w385141 l (w416691 (ρ true γ * κ i * (ρ false γ)⁻¹) * v - v' * w416691 (ρ true γ * κ i * (ρ false γ)⁻¹))) ∧
          (ρ false (T i) ≠ 1 → w046834 K c fun γ : Γ =>
            w385141 l (w411305 ((ρ false (γ * T i * γ⁻¹)).1 - 1) * v - v * w411305 ((ρ false (γ * T i * γ⁻¹)).1 - 1)))

end w810138.w527224
