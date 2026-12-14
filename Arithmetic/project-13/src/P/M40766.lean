import P.M79294

noncomputable section
namespace w439130.w906888.w682013.v992012.v479324.w306008
open w357961

variable {A : v166225} {n : ℕ} {K : v479324 A n} (h : K.w306008)
include h

theorem w311877 : (100 : ℝ) ≤ K.Q := by exact_mod_cast h.w118401
theorem w521076 : (1 : ℝ) ≤ K.Q := le_trans (by norm_num) h.w311877
theorem w955518 : (0 : ℝ) < K.Q := one_pos.trans_le h.w521076
theorem w719420 : (n : ℝ) ≤ K.Q := by exact_mod_cast h.w804391
theorem w654653 (i : ℕ) : (0 : ℝ) < (K.Q : ℝ) ^ i := pow_pos h.w955518 i
theorem v523752 (i : ℕ) : (1 : ℝ) ≤ (K.Q : ℝ) ^ i := one_le_pow₀ h.w521076
theorem v321964 {i j : ℕ} (hij : i ≤ j) : (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  pow_le_pow_right₀ h.w521076 hij
theorem w189020 {i j : ℕ} (hij : i < j) : 100 * (K.Q : ℝ) ^ i ≤ (K.Q : ℝ) ^ j :=
  calc 100 * (K.Q : ℝ) ^ i ≤ K.Q * (K.Q : ℝ) ^ i :=
        mul_le_mul_of_nonneg_right h.w311877 (h.w654653 i).le
    _ = (K.Q : ℝ) ^ (i + 1) := (pow_succ' _ _).symm
    _ ≤ (K.Q : ℝ) ^ j := h.v321964 hij
theorem w695891 {i j : ℕ} (hij : i < j) : 100 * K.Q ^ i ≤ K.Q ^ j := by
  exact_mod_cast h.w189020 hij
theorem w078410 (i : ℕ) : 1 ≤ K.Q ^ i := by exact_mod_cast h.v523752 i
theorem w388164 : 1 ≤ K.J := (h.v523752 60).trans h.w144903
theorem w705503 : 0 < K.J := one_pos.trans_le h.w388164
theorem w582702 : 1 ≤ K.lam := (h.v523752 60).trans h.w571296
theorem w885716 : 0 < K.lam := one_pos.trans_le h.w582702
theorem v170258 {x : ℝ} (hx : 0 ≤ x) {i j : ℕ} (hij : i < j) : 100 * (x / (K.Q : ℝ) ^ j) ≤
    x / (K.Q : ℝ) ^ i := by
  rw [← mul_div_assoc, div_le_div_iff₀ (h.w654653 j) (h.w654653 i)]
  calc 100 * x * (K.Q : ℝ) ^ i = x * (100 * (K.Q : ℝ) ^ i) := by ring
    _ ≤ x * (K.Q : ℝ) ^ j := mul_le_mul_of_nonneg_left (h.w189020 hij) hx
theorem w628091 (x : ℝ) {a i j : ℕ} (e : j = i + a) : (K.Q : ℝ) ^ a * (x / (K.Q : ℝ) ^ j) =
    x / (K.Q : ℝ) ^ i := by
  have h₁ := (h.w654653 a).ne'
  have h₂ := (h.w654653 i).ne'
  rw [e, pow_add]
  field_simp
omit h in
theorem w759747 (i : ℕ) : K.w485201 i = K.lam / (K.Q : ℝ) ^ i := rfl
omit h in
theorem w962076 : K.w485201 0 = K.lam := by rw [w759747, pow_zero, div_one]
theorem w317451 (i : ℕ) : 0 < K.w485201 i := div_pos h.w885716 (h.w654653 i)
theorem w841343 {i j : ℕ} (hij : i ≤ j) : K.w485201 j ≤ K.w485201 i :=
  div_le_div_of_nonneg_left h.w885716.le (h.w654653 i) (h.v321964 hij)
theorem w059576 {i j : ℕ} (hij : i < j) : 100 * K.w485201 j ≤ K.w485201 i := h.v170258 h.w885716.le hij
theorem w576254 {a i j : ℕ} (e : j = i + a) : (K.Q : ℝ) ^ a * K.w485201 j = K.w485201 i :=
  h.w628091 _ e
theorem w825735 (i : ℕ) : K.Q * K.w485201 (i + 1) = K.w485201 i := by
  simpa using h.w576254 (a := 1) (i := i) rfl
omit h in
theorem w418016 (i j : ℕ) : K.w485201 i * K.w485201 j = K.w485201 (i + j) * K.lam := by
  simp only [w759747, pow_add]
  ring
theorem w829988 {i : ℕ} (hi : i ≤ 60) : 1 ≤ K.w485201 i :=
  le_trans ((one_le_div (h.w654653 60)).2 h.w571296) (h.w841343 hi)
theorem w848826 : 0 < K.L := div_pos h.w705503 (h.w654653 13)
theorem w085039 : (K.Q : ℝ) ^ 13 * K.L = K.J := mul_div_cancel₀ _ (h.w654653 13).ne'
omit h in
theorem w905924 (i : ℕ) : K.L * K.w485201 i = K.w485201 (i + 13) * K.J := by
  simp only [w759747, v479324.L, pow_add]
  ring
theorem w326564 : K.S.v159054 ≤ 1 := h.tr.1.trans ((div_le_one (h.w654653 60)).2 (h.v523752 60))
theorem w224968 : K.S.η ≤ 1 := h.tr.2.trans ((div_le_one (h.w654653 60)).2 (h.v523752 60))
theorem w578368 : 0 < K.D₀ := h.w705503.trans_le h.low.2.2.1
theorem w209095 : K.S.w456622 ≤ K.μ := (le_mul_of_one_le_left h.w456622.1 (h.v523752 20)).trans
    h.w456622.2.1
theorem w837146 : 0 ≤ K.μ := h.w456622.1.trans h.w209095
theorem w096252 : (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ :=
  (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h.w578368.le (h.w582702.trans h.low.2.2.2))
      (h.w654653 20).le).trans
    h.w456622.2.2
theorem w547924 : (K.Q : ℝ) ^ 20 * K.J ≤ K.μ :=
  ((mul_le_mul_of_nonneg_left h.low.2.2.1 (h.w654653 20).le).trans h.w096252).trans
    (mul_le_of_le_one_left h.w837146 h.w224968)
theorem w284973 : 1 ≤ K.μ := (one_le_mul_of_one_le_of_one_le (h.v523752 20) h.w388164).trans
    h.w547924
theorem w259079 {x : ℝ} (hx : x ≤ (K.Q : ℝ) ^ 60 * K.μ) : x < K.S.card := hx.trans_lt h.w654594
theorem w886673 : 1 ≤ K.ρ := by exact_mod_cast h.w582702.trans h.low.2.2.2
omit h in
theorem w886234 : K.sig ^ 2 = K.S.κ := Real.sq_sqrt K.S.w963999
theorem w861241 : 57 / 100 * K.lam ≤ K.sig ∧ K.sig ≤ 64 / 100 * K.lam := by
  have h₀ := h.w885716
  obtain ⟨h₁, h₂⟩ := h.w927159
  exact ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩⟩
theorem w815583 : 0 < K.sig := lt_of_lt_of_le (by linarith [h.w885716]) h.w861241.1
theorem w086607 : n * K.S.κ ≤ 2 / 5 * K.Q * K.lam ^ 2 :=
  calc n * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) :=
        mul_le_mul h.w719420 h.w927159.2 K.S.w963999 h.w955518.le
    _ = _ := by ring
theorem w317795 : K.w485201 4 ≤ (⌈K.w485201 4⌉₊ : ℝ) ∧ (⌈K.w485201 4⌉₊ : ℝ) ≤ 2 * K.w485201 4 ∧ 0 < ⌈K.w485201 4⌉₊ ∧
    ⌈K.w485201 4⌉₊ ≤ K.ρ := by
  refine ⟨Nat.le_ceil _, ?_, Nat.ceil_pos.2 (h.w317451 4), Nat.ceil_le.2 ?_⟩
  · linarith [Nat.ceil_lt_add_one (h.w317451 4).le, h.w829988 (i := 4) (by norm_num)]
  · exact ((h.w841343 (Nat.zero_le 4)).trans_eq w962076).trans h.low.2.2.2

end w439130.w906888.w682013.v992012.v479324.w306008
