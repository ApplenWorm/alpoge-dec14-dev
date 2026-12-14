module
public import P.M82320
public import P.M00099
public import P.M51185

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w210965

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.v173046 Classical

variable {w : w883580.w178017} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

theorem w591781 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w883580.w849085 n a) (t : ℝ≥0) : w883580.w849085 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem w600466 (P : Nat.Primes) (n : ℕ) (a' : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (ha : ∀ α, w849085 n (a' α))
    (c : ℝ≥0) (v : v617641) :
    Eqv fun E : w131897 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n) => c • w720366 (w := w) P n (fun φ l => a' (φ, l)) E v := by
  intro γ E hE
  dsimp only
  rw [smul_comm γ c]
  congr 1
  by_cases h7 : 7 ≤ (P : ℕ)
  · exact w138643.w864002 P n h7 (fun φ l => a' (φ, l)) (fun φ i => ha (φ, i)) v hE γ
  · unfold w720366
    simp only [h7, ↓reduceDIte]
    exact w357961.w080701.w834850 γ

theorem w523689 (P : Nat.Primes) (n : ℕ) {k : ℕ} (ν : Fin k → ℤ) (nd : Fin k → v617641) (t : ℝ≥0)
    (c ρ₀ : Fin k → ℝ≥0) (g : Fin k → Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hst : ∀ i α, w849085 n (g i α))
    (C : ℝ≥0) (pt : ℤ × ℤ) :
    Eqv fun E : w131897 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n) =>
      C • v812354 (P : ℕ) (Finset.univ.image fun i => v617641.v500975 (P : ℕ) (some (ν i))) (w726541 (w := w) P n ν nd t c ρ₀ g E)
        (w917994 (P : ℕ) pt) := by
  intro γ E hE
  dsimp only
  rw [smul_comm γ C, w862898]
  congr 2
  funext u
  unfold w726541
  split_ifs with h
  · exact w600466 P n (fun α => (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀ h.choose) • g h.choose α)
      (fun α => w591781 (hst _ α) _) (t * c h.choose) (nd h.choose) γ E hE
  · exact w357961.w080701.w834850 γ

end w920300.v468098.w210965
