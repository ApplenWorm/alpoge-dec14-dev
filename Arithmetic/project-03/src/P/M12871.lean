import P.M15143
import P.M22364
import P.M23531
import P.M32891
import P.M15024

namespace w439130.v648205.w308999
open w439130.v447140.v804606 w439130.E.w980052

def w920831 (z : ℕ) : Prop := ∀ n : ℕ, Odd n → (fun x : ℕ => 2 ^ x)^[6] z ≤ n →
  Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n

theorem w634733 {A : ℕ → ℕ → ℕ → ℕ} (hA : w518217 A) {B : ℕ} (hB : ∀ n ≤ 3, A n 1 0 ≤ B) : w487288 B := by
  intro r x hr hsum w867565 hg i
  obtain ⟨n, rfl, two, three⟩ : ∃ n, r = n + 1 ∧ 2 ≤ n ∧ n ≤ 3 := ⟨r - 1, by omega, by omega, by omega⟩
  have h := w658676 hA w397538 w358349
    n 0 two x hsum hg w867565 i
  have hR : ((w351061.w856042 (∏ j, x j).natAbs : ℕ) : ℝ) = ∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    rfl
  rw [hR] at h
  simp only [Nat.cast_zero, zero_add, div_one] at h
  rw [show ((n.choose 2 : ℕ) : ℝ) + 1 = ((n.choose 2 + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at h
  have one : (1 : ℝ) ≤ ∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    exact Nat.one_le_cast.2 (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have four : n.choose 2 + 1 ≤ 4 := Nat.succ_le_succ (Nat.choose_le_choose 2 three)
  exact h.trans (mul_le_mul (Real.exp_le_exp.2 (Nat.cast_le.2 (hB n three))) (pow_le_pow_right₀ one four)
    (by positivity) (Real.exp_pos _).le)

theorem w389733 {u v : ℕ} (two : 2 ≤ u) (lt : u + 1 ≤ v) : 24 + 2 * 2 ^ 2 ^ u < 2 ^ 2 ^ v := by
  have h₁ : 2 ^ 2 ≤ 2 ^ u := Nat.pow_le_pow_right two_pos two
  have h₂ : 2 ^ (u + 1) ≤ 2 ^ v := Nat.pow_le_pow_right two_pos lt
  have h₃ : 2 ^ 4 ≤ 2 ^ 2 ^ u := Nat.pow_le_pow_right two_pos h₁
  have h₄ : 2 ^ (2 ^ u + 2) ≤ 2 ^ 2 ^ v := Nat.pow_le_pow_right two_pos (by omega)
  rw [pow_add] at h₄
  omega

theorem w168711 (h z : ℕ) : (fun x : ℕ => 2 ^ x)^[h] z = w351061.w719260 h z := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply', ih, w351061.w719260]

theorem w711713 (z : ℕ) (hz : 421 ≤ z) : w920831 z := fun n odd le => by
  obtain ⟨y, rfl⟩ : ∃ y, z = y + 400 + 1 := ⟨z - 401, by omega⟩
  refine w462419 (2 ^ 2 ^ w351061.w719260 4 (y + 400)) (w634733 (w972596 w582772
    w797762 w021305 w650896 w645750)
      fun m hm => w363232.w645837 (by omega) (by omega) (by omega)) n odd ?_
  rw [w168711, w351061.w719260, w351061.w719260] at le
  exact (w389733 (le_trans (by omega) (w742445 4 (y + 400))) (w808776 4 (y + 400) 1)).trans_le le

theorem w884596 : w920831 421 := w711713 421 le_rfl

end w439130.v648205.w308999
