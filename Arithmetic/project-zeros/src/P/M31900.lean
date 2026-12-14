module
public import P.M08549

@[expose] public section

open scoped BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086.w020183
open w883580.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

theorem w870655 {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : w865716 b c) {M : ℕ} {T d : ℝ} (w879478 : 100 ≤ T)
    (hn : (G.n : ℝ) ≤ T + 1) (hd : 0 ≤ d) (hM : G.M 0 ≤ M) (hQR : G.w005243 ≤ G.B₀) (w463900 : d * Real.log M ≤ T) :
    ((G.n : ℝ) + 2) * d * Real.log ((G.S * G.u * G.B₀ * G.w005243 : ℕ) : ℝ) ≤ T ^ 20 := by
  have w857782 : 1 ≤ T := by linarith
  have w332441 : G.B₀ ≤ M := (Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)).trans hM
  have hx : G.S * G.u * G.B₀ * G.w005243 ≤ M ^ 3 := by
    have h1 : G.S * G.B₀ = G.M 0 := by simp only [w865716.S, w865716.M, Nat.sub_zero]
    have h2 : G.u ≤ M := (Nat.le_of_dvd G.w892916 G.w680596).trans w332441
    have h3 : G.w005243 ≤ M := hQR.trans w332441
    calc G.S * G.u * G.B₀ * G.w005243 = (G.S * G.B₀) * G.u * G.w005243 := by ring
      _ ≤ M * M * M := by rw [h1]; gcongr
      _ = M ^ 3 := by ring
  have hx0 : 0 < G.S * G.u * G.B₀ * G.w005243 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.w892916)
      (Nat.pos_of_ne_zero (NeZero.ne G.w005243))
  have hl : Real.log ((G.S * G.u * G.B₀ * G.w005243 : ℕ) : ℝ) ≤ 3 * Real.log (M : ℝ) := by
    have h0 : (0 : ℝ) < ((G.S * G.u * G.B₀ * G.w005243 : ℕ) : ℝ) := by exact_mod_cast hx0
    have hc : ((G.S * G.u * G.B₀ * G.w005243 : ℕ) : ℝ) ≤ (M : ℝ) ^ 3 := by exact_mod_cast hx
    refine (Real.log_le_log h0 hc).trans (le_of_eq ?_)
    rw [Real.log_pow]
    norm_num
  have w911673 := mul_le_mul_of_nonneg_left hl hd
  have h7 : d * (3 * Real.log (M : ℝ)) ≤ 3 * T := by linarith only [w463900]
  have w376869 : (G.n : ℝ) + 2 ≤ 2 * T := by linarith only [hn, w879478]
  have w004267 : 0 ≤ d * Real.log ((G.S * G.u * G.B₀ * G.w005243 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((G.S * G.u * G.B₀ * G.w005243 : ℕ) : ℝ) := by exact_mod_cast hx0
    exact mul_nonneg hd (Real.log_nonneg this)
  calc ((G.n : ℝ) + 2) * d * Real.log ((G.S * G.u * G.B₀ * G.w005243 : ℕ) : ℝ)
      = ((G.n : ℝ) + 2) * (d * Real.log ((G.S * G.u * G.B₀ * G.w005243 : ℕ) : ℝ)) := by ring
    _ ≤ (2 * T) * (3 * T) := mul_le_mul w376869 (w911673.trans h7) w004267 (by positivity)
    _ = 6 * T ^ 2 := by ring
    _ ≤ T * T ^ 2 := by gcongr; linarith
    _ = T ^ 3 := by ring
    _ ≤ T ^ 20 := pow_le_pow_right₀ w857782 (by norm_num)

theorem w959331 {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : w865716 b c) (hn : 1 ≤ G.n) (k : ℕ) :
    G.w990750 k ≤ G.M 0 := by
  simp only [w865716.w990750, w865716.M, Nat.sub_zero]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right G.q₀.2.pos
  have h1 : 2 * G.e * (G.n - k - 1) ≤ 2 * G.e * (G.n - 1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : G.e + 2 * G.e * (G.n - 1) ≤ 2 * G.e * G.n := by
    obtain ⟨m, hm⟩ : ∃ m, G.n = m + 1 := ⟨G.n - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]
    ring_nf
    omega
  omega

theorem w167667 {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : w865716 b c) (k : ℕ) : G.M k ≤ G.M 0 := by
  simp only [w865716.M, Nat.sub_zero]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right G.q₀.2.pos (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))

end w883580.Field.v690086.w020183
