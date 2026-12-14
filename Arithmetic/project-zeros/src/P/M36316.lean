module

public import P.M13618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046.w759441

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383 w920300.v173046 w920300.v173046.w811983

variable {w : w883580.w178017}

theorem w327796 {P : Nat.Primes} {Γ : Type} {Z : w131897 → Γ} {x t ρ : (w.A.res P).M.F} (hρ : v050344 Z ρ)
    {ε m : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hm : 0 ≤ m) (hp : dist (w831599 Z x) t ≤ ε)
    (hx : dist x ρ ≤ m + 4 * ε) (hxn : w225675 t ^ 2 + m ^ 2 - 2 * ε * m ≤ w225675 x ^ 2) :
    dist ρ t ^ 2 ≤ 20 * ε * (m + w225675 t + 1) := by
  have hc := w140289 (X := (w.A.res P).M.F) Z
  obtain ⟨-, -, -, -, h5⟩ := w304560 hc.1 hc.2 x
  have key := h5 ρ hρ
  have w218842 : w831599 Z x = v767560.proj {y | v050344 Z y} x := rfl
  rw [← w218842, show w530770 x ρ = (w225675 x ^ 2 + w225675 ρ ^ 2 - dist x ρ ^ 2) / 2 from rfl] at key
  set p := w831599 Z x with w008784
  have hpn : w225675 p ≤ w225675 t + ε := by
    have := dist_triangle p t 0
    simp only [w225675] at *
    linarith
  have hpn0 : 0 ≤ w225675 p := dist_nonneg
  have w614121 : 0 ≤ w225675 t := dist_nonneg
  have w579870 : 0 ≤ dist x ρ := dist_nonneg
  have w469865 : dist x ρ ^ 2 ≤ (m + 4 * ε) ^ 2 := pow_le_pow_left₀ w579870 hx 2
  have hp2 : w225675 p ^ 2 ≤ (w225675 t + ε) ^ 2 := pow_le_pow_left₀ hpn0 hpn 2
  have ha : dist ρ p ^ 2 ≤ 2 * ε * w225675 t + 10 * ε * m + 17 * ε ^ 2 := by nlinarith
  have w631905 := dist_triangle ρ p t
  have w055743 : 0 ≤ dist p t := dist_nonneg
  have ha0 : 0 ≤ dist ρ p := dist_nonneg
  have hsq : dist ρ t ^ 2 ≤ 2 * dist ρ p ^ 2 + 2 * ε ^ 2 := by
    have h1 : dist ρ t ^ 2 ≤ (dist ρ p + dist p t) ^ 2 := pow_le_pow_left₀ dist_nonneg w631905 2
    nlinarith [sq_nonneg (dist ρ p - dist p t)]
  nlinarith

end w920300.v173046.w759441
