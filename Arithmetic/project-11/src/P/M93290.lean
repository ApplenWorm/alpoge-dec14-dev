import P.M14276

noncomputable section
namespace w403962.w816080
open w357961

namespace w444176
variable {A : v746865} {d : v622112 A} {n : ℕ} (K : w444176 d n)

theorem w057680 (i : ℕ) : K.w717789 i = K.w014017 / (K.Q : ℝ) ^ i := rfl

theorem w346492 : K.w717789 0 = K.w014017 := by
  rw [w057680, pow_zero, div_one]

theorem w545562 (i j : ℕ) :
    K.w717789 i * K.w717789 j = K.w717789 (i + j) * K.w014017 := by
  simp only [w057680, pow_add]
  ring

theorem w760867 (i : ℕ) :
    K.w861225 * K.w717789 i = K.w717789 (i + 13) * K.J := by
  simp only [w057680, w861225, pow_add]
  ring

end w444176

namespace w444176.w919035
variable {A : v746865} {d : v622112 A} {n : ℕ} {K : w444176 d n} (h : K.w919035)
include h

theorem w768790 : (100 : ℝ) ≤ K.Q := by exact_mod_cast h.w118401
theorem w521076 : (1 : ℝ) ≤ K.Q := by linarith [h.w768790]
theorem w955518 : (0 : ℝ) < K.Q := by linarith [h.w768790]
theorem w553468 : (n : ℝ) ≤ K.Q := by exact_mod_cast h.w804391
theorem w108856 (i : ℕ) : (0 : ℝ) < (K.Q : ℝ) ^ i := pow_pos h.w955518 i
theorem w429866 (i : ℕ) : (1 : ℝ) ≤ (K.Q : ℝ) ^ i := one_le_pow₀ h.w521076
theorem w360916 {i j : ℕ} (hij : i ≤ j) : (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  pow_le_pow_right₀ h.w521076 hij
theorem w473987 {i j : ℕ} (hij : i < j) : 100 * (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  calc 100 * (K.Q : ℝ) ^ i ≤ K.Q * (K.Q : ℝ) ^ i :=
        mul_le_mul_of_nonneg_right h.w768790 (h.w108856 i).le
    _ = (K.Q : ℝ) ^ (i + 1) := (pow_succ' _ _).symm
    _ ≤ (K.Q : ℝ) ^ j := h.w360916 hij
theorem w811410 {i j : ℕ} (hij : i < j) : 100 * K.Q ^ i ≤ K.Q ^ j := by
  exact_mod_cast h.w473987 hij
theorem w037240 (i : ℕ) : 1 ≤ K.Q ^ i := by exact_mod_cast h.w429866 i
theorem w388164 : 1 ≤ K.J := (h.w429866 60).trans h.w144903
theorem w705503 : 0 < K.J := one_pos.trans_le h.w388164
theorem w416030 : 1 ≤ K.w014017 := (h.w429866 60).trans h.w212723
theorem w355061 : 0 < K.w014017 := one_pos.trans_le h.w416030
theorem w402796 {x : ℝ} (hx : 0 ≤ x) {i j : ℕ} (hij : i < j) :
    100 * (x / (K.Q : ℝ) ^ j) ≤ x / (K.Q : ℝ) ^ i := by
  rw [← mul_div_assoc, div_le_div_iff₀ (h.w108856 j) (h.w108856 i), mul_right_comm,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.w473987 hij) hx |>.trans_eq' (by ring)
theorem w889977 (x : ℝ) {a i j : ℕ} (e : j = i + a) :
    (K.Q : ℝ) ^ a * (x / (K.Q : ℝ) ^ j) = x / (K.Q : ℝ) ^ i := by
  have := (h.w108856 a).ne'
  have := (h.w108856 i).ne'
  rw [e, pow_add]
  field_simp
theorem w978070 (i : ℕ) : 0 < K.w717789 i := div_pos h.w355061 (h.w108856 i)
theorem w216088 {i j : ℕ} (hij : i ≤ j) : K.w717789 j ≤ K.w717789 i :=
  div_le_div_of_nonneg_left h.w355061.le (h.w108856 i) (h.w360916 hij)
theorem w057182 {i j : ℕ} (hij : i < j) :
    100 * K.w717789 j ≤ K.w717789 i :=
  h.w402796 h.w355061.le hij
theorem w257874 {a i j : ℕ} (e : j = i + a) :
    (K.Q : ℝ) ^ a * K.w717789 j = K.w717789 i :=
  h.w889977 _ e
theorem w716782 (i : ℕ) : K.Q * K.w717789 (i + 1) = K.w717789 i := by
  simpa using h.w257874 (a := 1) (i := i) rfl
theorem w823120 {i : ℕ} (hi : i ≤ 60) : 1 ≤ K.w717789 i :=
  ((one_le_div (h.w108856 60)).2 h.w212723).trans (h.w216088 hi)
theorem w026634 : 0 < K.w861225 := div_pos h.w705503 (h.w108856 13)
theorem w486559 : (K.Q : ℝ) ^ 13 * K.w861225 = K.J :=
  mul_div_cancel₀ _ (h.w108856 13).ne'
theorem w742002 : K.level.w675907 ≤ 1 :=
  h.trace.1.trans ((div_le_one (h.w108856 60)).2 (h.w429866 60))
theorem w224968 : K.level.η ≤ 1 :=
  h.trace.2.trans ((div_le_one (h.w108856 60)).2 (h.w429866 60))
theorem w578368 : 0 < K.D₀ := h.w705503.trans_le h.low.2.2.1
theorem w837146 : 0 ≤ K.μ := h.w456622.1.trans h.w456622.2.1
theorem w259884 : (K.Q : ℝ) ^ 20 * K.J ≤ K.μ :=
  ((mul_le_mul_of_nonneg_left h.low.2.2.1 (h.w108856 20).le).trans h.w456622.2.2).trans
    (mul_le_of_le_one_left h.w837146 h.w224968)
theorem w284973 : 1 ≤ K.μ :=
  (one_le_mul_of_one_le_of_one_le (h.w429866 20) h.w388164).trans h.w259884
theorem w580372 {x : ℝ} (hx : x ≤ (K.Q : ℝ) ^ 60 * K.μ) : x < K.level.w473136.card :=
  hx.trans_lt h.w654594
theorem w886673 : 1 ≤ K.ρ := by exact_mod_cast h.w416030.trans h.low.2.2.2
theorem w877700 : K.w338779 ^ 2 = K.level.κ' :=
  Real.sq_sqrt (K.level.w963999.trans h.w001460.2.1)
theorem w797536 :
    57 / 100 * K.w014017 ≤ K.w338779 ∧ K.w338779 ≤ 64 / 100 * K.w014017 := by
  have := h.w355061
  obtain ⟨h₁, h₂, h₃⟩ := h.w001460
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩⟩
theorem w604020 : 0 < K.w338779 :=
  lt_of_lt_of_le (by linarith [h.w355061]) h.w797536.1
theorem w273181 : n * K.level.κ ≤ 2 / 5 * K.Q * K.w014017 ^ 2 :=
  calc n * K.level.κ ≤ K.Q * (2 / 5 * K.w014017 ^ 2) :=
        mul_le_mul h.w553468 (h.w001460.2.1.trans h.w001460.2.2) K.level.w963999 h.w955518.le
    _ = _ := by ring
theorem w096356 :
    K.w717789 4 ≤ (⌈K.w717789 4⌉₊ : ℝ) ∧ (⌈K.w717789 4⌉₊ : ℝ) ≤ 2 * K.w717789 4 ∧
      0 < ⌈K.w717789 4⌉₊ ∧ ⌈K.w717789 4⌉₊ ≤ K.ρ := by
  refine ⟨Nat.le_ceil _, ?_, Nat.ceil_pos.2 (h.w978070 4), Nat.ceil_le.2 ?_⟩
  · linarith [Nat.ceil_lt_add_one (h.w978070 4).le, h.w823120 (i := 4) (by norm_num)]
  · exact ((h.w216088 (Nat.zero_le 4)).trans_eq K.w346492).trans h.low.2.2.2

end w444176.w919035

end w403962.w816080
