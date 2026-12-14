module
public import P.M53687
public import P.M35476
public import P.M02033
public import P.M63565

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w938336

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

theorem w409104 {c c' : ℕ} (hcc : c ≤ c') {sc : w816080} {g : w566519} (hT : (100 : ℝ) ≤ sc.T)
    (w813904 : 1 ≤ g.β * sc.T) (hY : 0 ≤ sc.Y) {Pl w776805 σ : Type} [Fintype σ] {e : w561867 Pl w776805 σ} {st : σ → ℕ → ℝ → ℝ≥0}
    {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ} (h : w780015 c' sc g e st m l L q₀ N Q H) :
    w780015 c sc g e st m l L q₀ N Q H := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have w236722 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ w857782 hcc
  have w971392 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ w813904 hcc
  refine { h with w265841 := fun α => ?_, w118401 := fun α => ?_, w311812 := fun α => ?_, w833329 := fun π => ?_ }
  · have h1 := h.w265841 α
    have h2 : (0 : ℝ) ≤ (q₀ : ℝ) ^ m := by positivity
    nlinarith
  · have h1 := h.w118401 α
    have h2 : (0 : ℝ) ≤ (N α : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have h1 := h.w311812 α
    have h2 : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg hY _
    nlinarith
  · have h1 := h.w833329 π
    have hH : 0 ≤ H := le_trans zero_le_one h.w587268
    have h2 : (0 : ℝ) ≤ (Q (e.lo π) : ℝ) := Nat.cast_nonneg _
    have h3 : H * (g.β * sc.T) ^ c * 1 * Q (e.lo π) ≤ H * (g.β * sc.T) ^ c' * 1 * Q (e.lo π) := by gcongr
    linarith

theorem w415417 {c : ℕ} (hc : 1 ≤ c) {sc : w816080} {g : w566519} (hR : w111917 c sc g) {σ' : ℝ≥0}
    (hσ1 : 1 ≤ σ') {Θ : ℝ} (w813904 : Real.log (g.β * sc.T) ≤ Θ) (w981415 : sc.n * Real.log sc.Y ≤ Θ)
    (hΛ : ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ) :
    (100 : ℝ) ≤ sc.T ∧ 1 ≤ g.β * sc.T ∧ 0 ≤ sc.Y ∧ 2 ≤ Θ ∧ (sc.n : ℝ) ≤ Θ ∧
      ∀ c' : ℕ, c' ≤ c → ((σ' : ℝ) * sc.G * sc.T) ^ c' ≤ sc.ω.Λ := by
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) w879478
  have hβ : sc.T ≤ g.β := by
    have h1 : sc.T ^ c ≤ g.β := hR.2.2.2.1
    have h2 : sc.T ≤ sc.T ^ c := by
      calc sc.T = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ c := pow_le_pow_right₀ w857782 hc
    linarith
  have w320978 : 100 * 100 ≤ g.β * sc.T := by nlinarith
  refine ⟨w879478, by linarith, ?_, ?_, ?_, ?_⟩
  · have h1 : (g.β * sc.T) ^ c ≤ sc.lo := hR.2.2.2.2.1
    have h2 : sc.lo ≤ sc.Y := sc.w498222
    have h3 : (0 : ℝ) ≤ (g.β * sc.T) ^ c := by positivity
    linarith
  · have h1 : (2 : ℝ) ≤ Real.log (g.β * sc.T) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have he : Real.exp 2 ≤ 10000 := by
        have h0 := Real.exp_one_lt_d9
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        nlinarith [Real.exp_pos 1]
      linarith
    linarith
  · have h1 : (1 : ℝ) ≤ Real.log sc.Y := sc.w620384
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    nlinarith
  · intro c' hc'
    have h1 : (1 : ℝ) ≤ (σ' : ℝ) * sc.G * sc.T := by
      have ha : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
      have w417284 : (1 : ℝ) ≤ sc.G := le_trans w857782 sc.w935568
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha w417284) w857782
    exact le_trans (pow_le_pow_right₀ h1 hc') hΛ

theorem w124611 {K a c : ℕ} (hc : a + K ≤ c) {Θ : ℝ} (hΘ : 2 ≤ Θ) : (K : ℝ) * Θ ^ a ≤ Θ ^ c := by
  have hcs : c = a + (c - a) := by omega
  rw [hcs, pow_add, mul_comm (Θ ^ a)]
  have h1 : (K : ℝ) ≤ Θ ^ (c - a) := by
    have h2 : (K : ℝ) ≤ 2 ^ (c - a) := by
      have h3 : K < 2 ^ K := Nat.lt_two_pow_self
      have h4 : 2 ^ K ≤ 2 ^ (c - a) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast (le_of_lt (lt_of_lt_of_le h3 h4))
    exact le_trans h2 (pow_le_pow_left₀ (by norm_num) hΘ _)
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) _)

theorem w329189 (w : w883580.w178017) (f C : w.A.M.F) {a : ℝ} (ha : 0 ≤ a) :
    2 * a * w530770 f C - a ^ 2 * w225675 C ^ 2 ≤ w225675 f ^ 2 := by
  have h1 : w530770 f C ≤ w225675 f * w225675 C := le_trans (le_abs_self _) (w248048 f C)
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * a)
  nlinarith [sq_nonneg (w225675 f - a * w225675 C)]

theorem w491613 (w : w883580.w178017) (x y : w.A.M.F) : w225675 x ≤ w225675 y + dist x y := by
  have h1 := v758105 x y
  have h2 := (abs_le.1 (w248048 x y)).2
  have h3 := dist_nonneg (x := x) (y := y)
  have h4 := w603083 x
  have h5 := w603083 y
  nlinarith [sq_nonneg (w225675 x - w225675 y - dist x y), sq_nonneg (w225675 x - w225675 y + dist x y)]

theorem w388231 {σ : Type} [Fintype σ] [DecidableEq σ] (N : σ → ℕ) [∀ α, NeZero (N α)] {Θ : ℝ}
    (hN : ∀ α, Real.log (N α) ≤ Θ) : Real.log (Fintype.card (w502244.Box N)) ≤ Fintype.card σ * Θ := by
  have hc : (Fintype.card (w502244.Box N) : ℝ) = ∏ α, (N α : ℝ) := by
    simp [w502244.Box, Fintype.card_pi, ZMod.card]
  rw [hc, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (N α))]
  calc ∑ α, Real.log (N α) ≤ ∑ _α : σ, Θ := Finset.sum_le_sum fun α _ => hN α
    _ = Fintype.card σ * Θ := by simp

end w920300.v307400.w938336
