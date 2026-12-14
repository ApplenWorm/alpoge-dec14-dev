module

public import P.M45704
public import P.M04716

@[expose] public section

namespace w920300.w124839

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

noncomputable def w341811 (η β a Δ : ℝ) : Finset ℕ :=
  (Finset.range (⌈(a + Δ) / η⌉₊ + 1)).filter fun s => a ≤ (s : ℝ) * η ∧ (s : ℝ) * η + β + η ≤ a + Δ

noncomputable def w596893 (η β a Δ : ℝ) (ψ : ℕ → ℝ) (u : ℝ) : ℝ :=
  Real.exp (-(u / 2)) * ∑ s ∈ w341811 η β a Δ, Real.exp ((s : ℝ) * η / 2) * w697876 η ψ s u

noncomputable def w901869 (η β : ℝ) (ψ : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), ψ k

open scoped Classical in
noncomputable def w318390 {κ : Type*} [Fintype κ] (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ)
    (w501155 : κ → G) (num : κ → ℕ) (S : κ → Finset ℕ) (w : κ → ℕ → ℝ) : G → ℝ → ℝ :=
  fun τ u => ∑ i with w501155 i = τ, ∑ s ∈ S i,
    w i s * w697876 η (φ τ ⌊(s : ℝ) * η⌋₊ (num i)) s u

open scoped Classical in
noncomputable def w873002 (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ) (w416359 : G) (n s : ℕ) :
    G → ℝ → ℝ :=
  fun τ u => if w416359 = τ then w697876 η (φ τ ⌊(s : ℝ) * η⌋₊ n) s u else 0

noncomputable def w211789 (γ : ℝ) (ψ : G → ℂ) (u0 T Δ : ℝ) (R : ℕ) (τ : G) (u : ℝ) : ℝ :=
  ∑ r ∈ Finset.range R, if (r : ℝ) * Δ ≤ u ∧ u < ((r : ℝ) + 1) * Δ then
    (∫ v in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ v) / Δ else 0

end w920300.w124839
