module

public import Mathlib

@[expose] public section

open Finset Filter Topology
namespace w357961.v174784.w647763

theorem w193392 {a C D : ℝ} (h : ∀ k : ℕ, 1 ≤ k → k * a ≤ C + D * Real.log k) : a ≤ 0 := by
  have w463900 : Tendsto (fun k : ℕ => Real.log k / k) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun k : ℕ => C / k + D * (Real.log k / k)) atTop (𝓝 (0 + D * 0)) :=
    (tendsto_const_div_atTop_nhds_zero_nat C).add (w463900.const_mul D)
  rw [mul_zero, add_zero] at lim
  refine ge_of_tendsto lim (eventually_atTop.2 ⟨1, fun k hk => ?_⟩)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← mul_div_assoc, ← add_div, le_div_iff₀ hk', mul_comm]
  exact h k hk

theorem telescope {𝔲 h : ℝ → ℝ} {η : ℝ} {n : ℕ}
    (step : ∀ k < n, h ((k + 1) * η) - h (k * η) ≤ 𝔲 ((k + 2) * η) - 𝔲 ((k + 1) * η)) :
    h (n * η) - h 0 ≤ 𝔲 ((n + 1) * η) - 𝔲 η := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := ih fun k hk => step k (by omega)
    have h₂ := step n (by omega)
    have e : ((n + 1 : ℕ) + 1 : ℝ) = n + 2 := by push_cast; ring
    rw [e, Nat.cast_succ]
    linarith

theorem w432564 {𝔲 h : ℝ → ℝ} (w414011 : Continuous 𝔲) (hh : Continuous h)
    (step : ∀ η r, 0 < η → η ≤ r → r + η ≤ 1 → h r - h (r - η) ≤ 𝔲 (r + η) - 𝔲 r) :
    h 1 - h 0 ≤ 𝔲 1 - 𝔲 0 := by
  have w484530 : ∀ n : ℕ, h (1 - 1 / (n + 1)) - h 0 ≤ 𝔲 1 - 𝔲 (1 / (n + 1)) := by
    intro n
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hη : (0 : ℝ) < 1 / (n + 1) := by positivity
    have one : (n + 1 : ℝ) * (1 / (n + 1)) = 1 := by field_simp
    have := telescope (𝔲 := 𝔲) (h := h) (η := 1 / (n + 1)) (n := n) fun k hk => by
      have hk' : (k + 1 : ℝ) ≤ n := by exact_mod_cast hk
      have w450000 : (0 : ℝ) ≤ k := by positivity
      have := step (1 / (n + 1)) ((k + 1) * (1 / (n + 1))) hη (by nlinarith) (by nlinarith)
      convert this using 3 <;> ring
    rwa [one, show (n : ℝ) * (1 / (n + 1)) = 1 - 1 / (n + 1) by linarith] at this
  have zero : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have one : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using zero.const_sub 1
  exact le_of_tendsto_of_tendsto' (((hh.tendsto 1).comp one).sub_const _)
    (((w414011.tendsto 0).comp zero).const_sub _) w484530

end w357961.v174784.w647763
