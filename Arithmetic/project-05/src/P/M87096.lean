module
public import P.M00949

@[expose] public section

noncomputable section
namespace w439130.w859866.w451509

namespace w723824

theorem w342373 (r : ℕ) {M : ℕ} (hM : 1 ≤ M) {p : ℕ} (hp : 1 ≤ p) :
    (r : ℝ) ≤ (if p < (r + 1) ^ M then ((r : ℝ) + 1) else 1) * (p : ℝ) ^ (1 / (M : ℝ)) := by
  have hε : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
  have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ (1 / (M : ℝ)) := Real.one_le_rpow (by exact_mod_cast hp) hε
  split_ifs with h
  · calc (r : ℝ) ≤ (r : ℝ) + 1 := by linarith
      _ = ((r : ℝ) + 1) * 1 := (mul_one _).symm
      _ ≤ ((r : ℝ) + 1) * (p : ℝ) ^ (1 / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hp1 (by positivity)
  · rw [one_mul]
    have hle : (((r + 1) ^ M : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast not_lt.1 h
    have w646646 : M ≠ 0 := by omega
    calc (r : ℝ) ≤ (r : ℝ) + 1 := by linarith
      _ = (((r : ℝ) + 1) ^ M) ^ (1 / (M : ℝ)) := by
          rw [one_div, Real.pow_rpow_inv_natCast (by positivity) w646646]
      _ = (((r + 1) ^ M : ℕ) : ℝ) ^ (1 / (M : ℝ)) := by push_cast; rfl
      _ ≤ (p : ℝ) ^ (1 / (M : ℝ)) := Real.rpow_le_rpow (by positivity) hle hε

end w723824

open w723824 in
theorem w585842 : w723824 := by
  intro r M n hM hn
  set T : ℕ := (r + 1) ^ M with hT
  set s := n.primeFactors with hs
  have hε : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
  have hc1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hpos : ∀ p ∈ s, 1 ≤ p := fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have w728137 : ((∏ p ∈ s, p : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have w870854 : ∏ p ∈ s, (p : ℝ) ^ (1 / (M : ℝ)) ≤ (n : ℝ) ^ (1 / (M : ℝ)) := by
    rw [Real.finsetProd_rpow s _ (fun p _ => Nat.cast_nonneg p), ← Nat.cast_prod]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) w728137 hε
  have hcard : (s.filter (fun p : ℕ => p < T)).card ≤ T := by
    calc (s.filter (fun p : ℕ => p < T)).card ≤ (Finset.range T).card := by
          refine Finset.card_le_card fun p hp => ?_
          rw [Finset.mem_filter] at hp
          exact Finset.mem_range.2 hp.2
      _ = T := Finset.card_range _
  have hfac : ∏ p ∈ s, (if p < T then ((r : ℝ) + 1) else 1) ≤ (w843416 r M : ℝ) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, w843416]
    push_cast
    exact pow_le_pow_right₀ hc1 hcard
  calc (r : ℝ) ^ s.card = ∏ p ∈ s, (r : ℝ) := (Finset.prod_const _).symm
    _ ≤ ∏ p ∈ s, ((if p < T then ((r : ℝ) + 1) else 1) * (p : ℝ) ^ (1 / (M : ℝ))) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg r)
          (fun p hp => w342373 r hM (hpos p hp))
    _ = (∏ p ∈ s, (if p < T then ((r : ℝ) + 1) else 1)) * ∏ p ∈ s, (p : ℝ) ^ (1 / (M : ℝ)) :=
        Finset.prod_mul_distrib
    _ ≤ (w843416 r M : ℝ) * (n : ℝ) ^ (1 / (M : ℝ)) :=
        mul_le_mul hfac w870854 (Finset.prod_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)
          (Nat.cast_nonneg _)

end w439130.w859866.w451509
