import P.M78181
import P.M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open w399838.X
set_option autoImplicit false
noncomputable section
namespace w581521.w608183
open Matrix
section w897701
variable {K : Type} [Field K] (v : Val K)
variable {n : ℕ} (L : w148367 n)
variable [CharZero K]
end w897701
section w030312
variable {n : ℕ} (L : w148367 n) (K : Type) [Field K] [CharZero K]
variable {L K}
end w030312
section w071297
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] [CharZero K]
end w071297
theorem w181388 [w399838.T.Sc] : w581521.w608183.T.w643235 := by
  intro c
  refine ⟨c, fun n L K _ _ v b ok => ?_⟩
  obtain ⟨w747348, hf⟩ := w615820 v L ok
  have w277002 : (0 : ℝ) ≤ b := by linarith
  refine ⟨(Subgroup.closure_le _).2 ?_, ?_, ?_⟩
  · rintro g ⟨y, hn, hg⟩
    exact w669727 hn hg
  · rintro y g k ⟨hn, hg⟩ hk
    have w437290 : ad L K (k.1 *ᵥ y) = w254215 k (ad L K y) := hk.w819044 k.mul_inv y
    refine ⟨by rw [w437290]; exact hn.map (w254215 k), ?_⟩
    rw [w437290, ← IsNilpotent.map_exp hn (w254215 k), ← hg]
    rfl
  · intro y hy
    refine ⟨w410651 hy, ⟨hy, rfl⟩, ⟨by rw [w581521.L.w846479]; exact hy.neg, ?_⟩, ?_⟩
    · show IsNilpotent.exp (-ad L K y) = _
      rw [w581521.L.w846479]
    intro r w575353 w744003 hr
    have hA := w265183 v L w575353 hr
    show w779333 v (b ^ c * r) (IsNilpotent.exp (ad L K y) - 1)
    rw [IsNilpotent.exp_eq_sum (w537132 hy)]
    have hn2 := ok.1
    rcases n with _ | m
    · intro i; exact i.elim0
    rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, add_sub_cancel_right]
    refine Finset.sum_induction _ (w779333 v (b ^ c * r)) (fun _ _ p q => p.add q)
      (fun _ _ => by simpa using mul_nonneg (pow_nonneg w277002 c) w575353) fun i hi => ?_
    have hi' : i + 1 ≤ c := by have := Finset.mem_range.1 hi; omega
    have hq : v.ν ((((i + 1).factorial : ℚ)⁻¹ : ℚ) : K) ≤ b := by
      rw [Rat.cast_inv, Rat.cast_natCast, map_inv₀]
      have h1 := hf (i + 1) (by omega)
      have hp : 0 < v.ν ((i + 1).factorial : K) := by
        by_contra hh; push_neg at hh; nlinarith [v.ν.nonneg ((i + 1).factorial : K)]
      calc (v.ν ((i + 1).factorial : K))⁻¹ = (v.ν ((i + 1).factorial : K))⁻¹ * 1 := (mul_one _).symm
        _ ≤ (v.ν ((i + 1).factorial : K))⁻¹ * (b * v.ν ((i + 1).factorial : K)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hp.le)
        _ = b := by field_simp
    refine w232738 (w370195 hq w277002 (w517150 w575353 hA (i + 1))) ?_
    calc b * r ^ (i + 1) = b * r ^ i * r := by ring
      _ ≤ b * b ^ i * r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w575353 w744003 i) w277002) w575353
      _ = b ^ (i + 1) * r := by ring
      _ ≤ b ^ c * r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w747348 hi') w575353
end w581521.w608183
