import P.M38193
import P.M46223
import P.M32103

set_option autoImplicit false
noncomputable section
namespace w581521.w933418
open Matrix

def w403576 {p : ℕ} (v : v921748 p) : Prop := ∃ u : w692049.w793557 p, w293723.w686899 u ∧ ∀ x, x ∈ v.V ↔ u.ν x ≤ 1
def w440603 (S : w911996) : Prop := ∀ D c 𝔱, w524132 D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : v088177) (l : ℕ) (H : w692049.w555103 s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (K : IntermediateField ℚ ℂ) (𝒢 : Set (w132440 (S.C D) s K N₀)), s.L = H.L ∧ w476069.Std H ∧
  (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ w176095 (S.C D) s 𝒢 ∧
  ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : v921748 p, (∀ M ∈ w015331 D.n p, w581013 v (S.C D) M 0) ∧
    ((∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1) → ∃ δ, w396890 v (S.C D) r (3 * m) c 𝔱 δ ∧
      (w403576 v → ∃ 𝒜 Φ, w840879 v (S.C D) s H 𝒜 Φ 𝒢 c δ ∧ w164906 𝒜 r (3 * m) c 𝔱))

end w581521.w933418
