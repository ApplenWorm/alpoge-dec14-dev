module
public import P.M47958

@[expose] public section

noncomputable section
namespace w439130.w859866

namespace w063920

def w255153 (n : ℕ) : ℝ := if n.Prime then 0 else ArithmeticFunction.vonMangoldt n

theorem w770738 (n : ℕ) : 0 ≤ w255153 n := by
  unfold w255153
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

theorem w984569 : Summable fun n : ℕ => w255153 n / (n : ℝ) := by
  have h := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (q := 1) (0 : ZMod 1)
  convert h using 2 with n
  unfold w255153
  congr 1
  split_ifs
  · rfl
  · simp [ArithmeticFunction.vonMangoldt.residueClass, Subsingleton.elim (n : ZMod 1) 0]

theorem v504607 (x : ℝ) (n : ℕ) : 0 ≤ w255153 n / (n : ℝ) ^ x :=
  div_nonneg (w770738 n) (Real.rpow_nonneg (Nat.cast_nonneg n) x)

theorem w510239 (x : ℝ) (hx : 1 ≤ x) (n : ℕ) :
    w255153 n / (n : ℝ) ^ x ≤ w255153 n / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [w255153]
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    apply div_le_div_of_nonneg_left (w770738 n) hpos
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ x := Real.rpow_le_rpow_of_exponent_le h1 hx

end w063920

open w063920 in
theorem w350189 : w063920 := by
  refine ⟨∑' n : ℕ, w255153 n / (n : ℝ), fun x hx => ?_⟩
  have hs : Summable fun n : ℕ => w255153 n / (n : ℝ) ^ x :=
    Summable.of_nonneg_of_le (v504607 x) (w510239 x hx.le) w984569
  exact ⟨hs, hs.tsum_le_tsum (w510239 x hx.le) w984569⟩

end w439130.w859866
