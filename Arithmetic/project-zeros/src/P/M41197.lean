module

public import P.M68843

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

def w603929 : Prop :=
  ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → w648824.w841544 sc →
    ∀ (ε Θ : ℝ) (r κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → r ≤ sc.n → (r : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
      ε⁻¹ ≤ Θ → Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ), kl ≤ i₀ → i₀ + w202795 ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → w202795 = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∀ m : ℕ, 1 ≤ m → m ≤ r →
    ∃ 𝓔 : Finset (w536022 κ m → ℤ), 𝓔.Nonempty ∧ Function.Injective (w877402 𝓔 N) ∧
      (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
        v477383.w623087 (w954675 (w := w) 𝓔 N ϖ R) (v477383.w062687 (5 * m : ℝ≥0) id (w204465 𝓔 N ϖ R))
            (w648824.v670591 sc 6) ∧
          ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
          (∀ (α : w536022 κ m) (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q →
            Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.w514595 sc Q (w437361 g i₀ kl w202795 α))) →
          ∀ ζ : ∀ α : w536022 κ m, w551197 w sc N₁ (w437361 g i₀ kl w202795 α), (∀ α, w648824.w464626 (ζ α)) →
            Le (w137588 (𝓔 := 𝓔) (N₁ := N₁)) (w204465 (w := w) 𝓔 N ϖ R)
              (w889322.smul (5 * m : ℝ≥0) (w889322.v361912 fun α => (ζ α).tow889322)) (C * r ^ 2 * √(ε * κ))

end w920300.Filter
