module

public import P.M48169
public import P.M30337

@[expose] public section

namespace w920300.w124839

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem w657871 {φ : G → ℕ → ℕ → ℕ → ℝ} {η β ε T Δ c1 γ : ℝ} {ψ : G → ℂ} {m R : ℕ}
    (hm : 4 ≤ m) (hΔ : Δ = 1 / (m : ℝ)) (hη : 0 < η) (w333829 : η ≤ β) (w116073 : β ≤ 1 / (4 * m))
    (hRT : (R : ℝ) * Δ ≤ T) :
    w318390 η φ (fun i : G × Fin R => i.1) (fun i : G × Fin R => w692613 ε T Δ i.2) (fun i : G × Fin R => w341811 η β ((i.2 : ℕ) * Δ) Δ) (fun (i : G × Fin R) (s : ℕ) => w276257 φ η β ε T Δ γ ψ i.1 i.2 * w831957 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2)) =
      fun τ u => w831957 ε T Δ c1 * w334233 (w077366 φ η β ε T Δ γ ψ R) τ u := by
  classical
  funext τ u
  have hfl : ∀ r : ℕ, ∀ s ∈ w341811 η β ((r : ℝ) * Δ) Δ, ⌊(s : ℝ) * η⌋₊ = ⌊(r : ℝ) * Δ⌋₊ := by
    intro r s hs
    unfold w341811 at hs
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hs
    rw [hΔ] at h1 h2 ⊢
    refine w613527 (by omega) h1 ?_
    have : (0 : ℝ) ≤ β := by linarith
    nlinarith
  have he : ∀ u : ℝ, Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := fun u => by
    rw [← Real.exp_add]; simp
  calc w318390 η φ (fun i : G × Fin R => i.1) (fun i : G × Fin R => w692613 ε T Δ i.2) (fun i : G × Fin R => w341811 η β ((i.2 : ℕ) * Δ) Δ) (fun (i : G × Fin R) (s : ℕ) => w276257 φ η β ε T Δ γ ψ i.1 i.2 * w831957 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2)) τ u
      = ∑ r : Fin R, ∑ s ∈ w341811 η β (((r : ℕ) : ℝ) * Δ) Δ,
          w276257 φ η β ε T Δ γ ψ τ r * w831957 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
            w697876 η (φ τ ⌊(s : ℝ) * η⌋₊ (w692613 ε T Δ r)) s u := by
        unfold w318390
        rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single τ]
        · simp
        · intro τ' _ h
          simp [h]
        · simp
    _ = ∑ r ∈ Finset.range R, ∑ s ∈ w341811 η β ((r : ℝ) * Δ) Δ,
          w276257 φ η β ε T Δ γ ψ τ r * w831957 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
            w697876 η (φ τ ⌊(s : ℝ) * η⌋₊ (w692613 ε T Δ r)) s u :=
        Fin.sum_univ_eq_sum_range (fun r : ℕ => ∑ s ∈ w341811 η β ((r : ℝ) * Δ) Δ,
          w276257 φ η β ε T Δ γ ψ τ r * w831957 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
            w697876 η (φ τ ⌊(s : ℝ) * η⌋₊ (w692613 ε T Δ r)) s u) R
    _ = ∑ r ∈ Finset.range R, w831957 ε T Δ c1 * (Real.exp (u / 2) *
          (w276257 φ η β ε T Δ γ ψ τ r * w129880 φ η β ε T Δ τ r u)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        unfold w129880 w596893 w796365
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [hfl r s hs]
        calc _ = w276257 φ η β ε T Δ γ ψ τ r * w831957 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
              w697876 η (φ τ ⌊(r : ℝ) * Δ⌋₊ (w692613 ε T Δ r)) s u *
                (Real.exp (u / 2) * Real.exp (-(u / 2))) := by rw [he, mul_one]
          _ = _ := by ring
    _ = w831957 ε T Δ c1 * w334233 (w077366 φ η β ε T Δ γ ψ R) τ u := by
        unfold w334233 w077366
        rw [Finset.mul_sum, Finset.mul_sum]

end w920300.w124839
