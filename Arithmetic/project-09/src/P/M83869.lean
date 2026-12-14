import P.M42243

namespace w439130.v861911.v633830
open w439130.v861911

private theorem w310166 (e : ℕ → ℕ) (n : ℕ) : n ≤ w609506 e n := by
  unfold w609506
  omega

private theorem w761025 (e : ℕ → ℕ) (U j : ℕ) : w892801 e U j ≤ w892801 e U (j + 1) := by
  unfold w892801
  rw [Function.iterate_succ_apply']
  exact w310166 e _

private theorem w603507 (e : ℕ → ℕ) (U : ℕ) : Monotone (w892801 e U) :=
  monotone_nat_of_le_succ (w761025 e U)

private theorem w509000 (e : ℕ → ℕ) (U j : ℕ) : U ≤ w892801 e U j := by
  have h := w603507 e U (Nat.zero_le j)
  simpa [w892801] using h

private theorem w821232 {a b : ℕ} (h : a ≤ b) : w724329 a ≤ w724329 b := by
  unfold w724329
  calc (a + 2) ^ (2 * (a + 2) ^ 2) ≤ (b + 2) ^ (2 * (a + 2) ^ 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (2 * (b + 2) ^ 2) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2))

private theorem v555435 (e : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (n d j : ℕ) (hj : j ≤ w297667 n) :
    B (w892801 e (w297667 n) j) d ≤ lift e B n d := by
  unfold lift w341072
  exact Finset.le_sup (f := fun j => B (w892801 e (w297667 n) j) d) (Finset.mem_range.2 (by omega))

private theorem w106341 (n : ℕ) : n + 3 ≤ w297667 n := by
  unfold w297667
  omega

theorem w098952 : w592813 :=
  ⟨w509000, fun e U _ _ h => w603507 e U h, fun _ _ h => w821232 h, v555435,
    w106341⟩

end w439130.v861911.v633830
