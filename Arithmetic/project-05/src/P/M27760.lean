module
public import P.M89084

@[expose] public section

namespace w439130.v648205.w308999

namespace v621234

open Finset

variable {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)

theorem v349721 (a b : K) (n : ℕ) :
    D^[n] (a * b) = ∑ w842588 ∈ antidiagonal n, (n.choose w842588.1 : K) * (D^[w842588.1] a * D^[w842588.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Finset.sum_antidiagonal_choose_succ_mul
      (fun i j => D^[i] a * D^[j] b), map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun w842588 hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    have hc : (n.choose w842588.2 : K) = n.choose w842588.1 := by
      rw [← hij, Nat.choose_symm_add]
    rw [hc, Derivation.leibniz, Derivation.leibniz, Derivation.map_natCast]
    simp only [smul_eq_mul, Function.iterate_succ_apply']
    ring

theorem v709094 (n : ℕ) : D^[n + 1] 1 = 0 := by
  rw [Function.iterate_succ_apply, Derivation.map_one_eq_zero]
  exact Function.iterate_fixed (map_zero D) n

noncomputable def w930249 : K →+* PowerSeries K where
  toFun z := PowerSeries.mk fun n => D^[n] z / n.factorial
  map_one' := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rcases n with _ | n
    · simp
    · simp [v709094]
  map_mul' a b := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, v349721, sum_div]
    refine sum_congr rfl fun w842588 hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    simp only [PowerSeries.coeff_mk]
    have h := Nat.add_choose_mul_factorial_mul_factorial w842588.1 w842588.2
    rw [← Nat.choose_symm_add, hij] at h
    have hc : (n.choose w842588.1 : K) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have h' : (n.factorial : K) = n.choose w842588.1 * w842588.1.factorial * w842588.2.factorial := by
      exact_mod_cast h.symm
    rw [h']
    field_simp
  map_zero' := by
    ext n
    simp [Function.iterate_fixed (map_zero D)]
  map_add' a b := by
    ext n
    simp [add_div]

end v621234

theorem v393700 : v621234 := fun _ _ _ D =>
  ⟨v621234.w930249 D, fun _ _ => by simp [v621234.w930249]⟩

end w439130.v648205.w308999
