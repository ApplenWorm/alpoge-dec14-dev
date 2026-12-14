module
public import P.M24752

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

namespace w883580
open w357961

namespace w816080
variable (sc : w816080)

theorem w434564 : sc.ω.S.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h1 := sc.ω.w654244
  rw [h, Finset.sum_empty] at h1
  exact zero_ne_one h1

theorem w581903 : (7 : ℝ) ≤ sc.Y := by
  obtain ⟨P, hP⟩ := sc.w434564
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.w899016 P hP
  exact h7.trans (sc.w694196 P hP).2

theorem w498222 : sc.lo ≤ sc.Y := by
  obtain ⟨P, hP⟩ := sc.w434564
  exact (sc.w694196 P hP).1.trans (sc.w694196 P hP).2

theorem w620384 : 1 ≤ Real.log sc.Y := by
  rw [Real.le_log_iff_exp_le (by linarith [sc.w581903])]
  have := Real.exp_one_lt_d9
  linarith [sc.w581903]

theorem w041072 : Real.log sc.Y ≤ sc.T := by
  have hn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.w098468
  have hl := sc.w620384
  nlinarith [sc.w746105]

theorem w971371 : (sc.n : ℝ) ≤ sc.T := by
  have hn : (0 : ℝ) ≤ sc.n := by positivity
  have hl := sc.w620384
  nlinarith [sc.w746105]

theorem w470370 : sc.ω.Λ ≤ sc.Y ^ 2 := by
  have w180309 := sc.w581903
  have hΛ := sc.ω.w077387
  have h1 : (1 : ℝ) ≤ (∑ P ∈ sc.ω.S, Real.log ((P : ℕ) : ℝ)) / sc.ω.Λ := by
    rw [← sc.ω.w654244, Finset.sum_div]
    exact Finset.sum_le_sum fun P hP => sc.ω.w719171 P hP
  have h2 : sc.ω.Λ ≤ ∑ P ∈ sc.ω.S, Real.log ((P : ℕ) : ℝ) := by
    rw [le_div_iff₀ hΛ, one_mul] at h1
    exact h1
  have h3 : ∑ P ∈ sc.ω.S, Real.log ((P : ℕ) : ℝ) ≤ sc.ω.S.card * Real.log sc.Y := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun P hP => Real.log_le_log ?_ (sc.w694196 P hP).2
    exact_mod_cast (P.2.pos)
  have h4 : (sc.ω.S.card : ℝ) ≤ sc.Y + 1 := by
    have hc : sc.ω.S.card ≤ (Finset.range (⌊sc.Y⌋₊ + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ)) ?_ ?_
      · intro P hP
        have hle : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
        simp only [Finset.coe_range, Set.mem_Iio]
        exact Nat.lt_succ_of_le (Nat.le_floor hle)
      · intro P _ Q _ h
        exact Subtype.val_injective h
    rw [Finset.card_range] at hc
    have : ((⌊sc.Y⌋₊ + 1 : ℕ) : ℝ) ≤ sc.Y + 1 := by
      push_cast
      linarith [Nat.floor_le (show (0 : ℝ) ≤ sc.Y by linarith)]
    exact (by exact_mod_cast hc : (sc.ω.S.card : ℝ) ≤ ((⌊sc.Y⌋₊ + 1 : ℕ) : ℝ)).trans this
  have h5 : Real.log sc.Y ≤ sc.Y - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have w911673 : 0 ≤ Real.log sc.Y := by linarith [sc.w620384]
  have h7 : (sc.ω.S.card : ℝ) * Real.log sc.Y ≤ (sc.Y + 1) * (sc.Y - 1) :=
    mul_le_mul h4 h5 w911673 (by linarith)
  nlinarith

theorem w094514 : 20 * Real.log (sc.G / sc.e) ≤ 2 * sc.T := by
  have hG : 0 < sc.G := by linarith [sc.w487912, sc.w935568]
  have w415612 : 0 < sc.G / sc.e := div_pos hG sc.w126749
  have hY : 0 < sc.Y := by linarith [sc.w581903]
  have h1 : (sc.G / sc.e) ^ 20 ≤ sc.Y ^ 2 := sc.w659948.trans sc.w470370
  have h2 := Real.log_le_log (pow_pos w415612 20) h1
  rw [Real.log_pow, Real.log_pow] at h2
  push_cast at h2
  linarith [sc.w041072]

theorem w815338 : Real.log (sc.G / sc.e) ≤ sc.T := by
  have := sc.w094514
  have hT : 0 ≤ sc.T := by linarith [sc.w487912]
  linarith

end w816080

theorem w610878 {c : ℕ} (hc : 1 ≤ c) {sc : w816080} {g : w566519} (h : w111917 c sc g) :
    Real.log g.β ≤ sc.T := by
  obtain ⟨-, hW⟩ := h
  obtain ⟨-, -, w874779, hlo, -⟩ := hW
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w236722 : sc.T ≤ sc.T ^ c := le_self_pow₀ w857782 (by omega)
  have hβ : (1 : ℝ) ≤ g.β := by linarith
  have w813904 : g.β ≤ g.β * sc.T := le_mul_of_one_le_right (by linarith) w857782
  have w320978 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have w971392 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ w320978 (by omega)
  have hle : g.β ≤ sc.Y := w813904.trans (w971392.trans (hlo.trans sc.w498222))
  exact (Real.log_le_log (by linarith) hle).trans sc.w041072

end w883580
