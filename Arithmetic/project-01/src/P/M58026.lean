module
public import P.M58381

@[expose] public section

namespace w439130.v262029.w988133.v633830

private theorem w041428 {n : ℕ} (hn : 4 ≤ n) : 4 * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    omega

private theorem w542757 {M e : ℕ} (hM : 10 ≤ M) (he : 2 ≤ e) :
    (2 * M * 2 ^ e + 2) ^ M * (1 + 2 ^ M) ≤ 2 ^ (M ^ 2 * e) := by
  have h4 := w041428 (n := M) (by omega)
  have hpos : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have hbase : 2 * M * 2 ^ e + 2 ≤ 2 ^ (e + M) := by
    rw [pow_add]
    nlinarith
  have w313712 : 1 + 2 ^ M ≤ 2 ^ (M + 1) := by
    have := Nat.one_le_two_pow (n := M)
    rw [pow_succ]
    omega
  have w354342 : (e + M) * M + (M + 1) ≤ M ^ 2 * e := by
    obtain ⟨n, rfl⟩ : ∃ n, M = n + 10 := ⟨M - 10, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, e = d + 2 := ⟨e - 2, by omega⟩
    ring_nf
    nlinarith [Nat.zero_le (n ^ 2 * d), Nat.zero_le (n * d), Nat.zero_le (n ^ 2)]
  calc (2 * M * 2 ^ e + 2) ^ M * (1 + 2 ^ M) ≤ (2 ^ (e + M)) ^ M * 2 ^ (M + 1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hbase M) w313712
    _ = 2 ^ ((e + M) * M + (M + 1)) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (M ^ 2 * e) := Nat.pow_le_pow_right (by norm_num) w354342

private theorem w656114 {M e : ℕ} (hM : 10 ≤ M) (he : 2 ≤ e) :
    2 * 2 ^ e * (1 + M * 2 ^ M) ≤ 2 ^ (M ^ 2 * e) := by
  have hlt : M + 1 ≤ 2 ^ M := Nat.lt_two_pow_self
  have hpos : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  have hsq : 1 + M * 2 ^ M ≤ 2 ^ (2 * M) := by
    rw [two_mul, pow_add]
    nlinarith
  have w354342 : 1 + e + 2 * M ≤ M ^ 2 * e := by
    obtain ⟨n, rfl⟩ : ∃ n, M = n + 10 := ⟨M - 10, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, e = d + 2 := ⟨e - 2, by omega⟩
    ring_nf
    nlinarith [Nat.zero_le (n ^ 2 * d), Nat.zero_le (n * d), Nat.zero_le (n ^ 2)]
  calc 2 * 2 ^ e * (1 + M * 2 ^ M) ≤ 2 * 2 ^ e * 2 ^ (2 * M) := Nat.mul_le_mul_left _ hsq
    _ = 2 ^ (1 + e + 2 * M) := by rw [pow_add, pow_add, pow_one]
    _ ≤ 2 ^ (M ^ 2 * e) := Nat.pow_le_pow_right (by norm_num) w354342

theorem w948056 : w054460 := by
  intro M K hM
  refine ⟨fun k => (2 : ℝ) ^ M ^ (2 * (K - k) + 2),
    fun k => 2 * M * 2 ^ M ^ (2 * (K - (k + 1)) + 2), ?_, ?_, ?_⟩
  · simp
  · intro k _
    dsimp only
    have h1 : M < 2 ^ M := Nat.lt_two_pow_self
    have h2 : M ≤ M ^ (2 * (K - k) + 2) := Nat.le_self_pow (by omega) M
    have h3 : 2 ^ M ≤ 2 ^ M ^ (2 * (K - k) + 2) := Nat.pow_le_pow_right (by norm_num) h2
    exact_mod_cast h1.trans_le h3
  · intro k hk
    dsimp only
    obtain ⟨j, hj⟩ : ∃ j, K - (k + 1) = j := ⟨_, rfl⟩
    have hkj : K - k = j + 1 := by omega
    have hkj' : K - (k + 1) = j := hj
    simp only [hkj, hkj']
    set e := M ^ (2 * j + 2) with w878028
    have he : 2 ≤ e := by
      have : M ≤ M ^ (2 * j + 2) := Nat.le_self_pow (by omega) M
      omega
    have w354342 : M ^ (2 * (j + 1) + 2) = M ^ 2 * e := by rw [w878028, ← pow_add]; ring_nf
    rw [w354342]
    have hg := w542757 hM he
    have hs := w656114 hM he
    constructor
    · exact_mod_cast hg
    · have w048101 : (2 : ℝ) * 2 ^ e * (1 + M * 2 ^ M) ≤ 2 ^ (M ^ 2 * e) := by exact_mod_cast hs
      have hc : (0 : ℝ) < 2 ^ e := by positivity
      have hB : (0 : ℝ) < 2 ^ (M ^ 2 * e) := by positivity
      have w931902 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      have ha : (1 + (M : ℝ) * 2 ^ M) / 2 ^ (M ^ 2 * e) ≤ 1 / (2 * 2 ^ e) :=    by
        rw [div_le_div_iff₀ hB (by positivity)]
        linarith
      have hb : (M : ℝ) / ((((2 * M * 2 ^ e : ℕ) : ℝ)) + 1) ≤ 1 / (2 * 2 ^ e)   := by
        push_cast
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc (1 + (M : ℝ) * 2 ^ M) / 2 ^ (M ^ 2 * e) + M / ((((2 * M * 2 ^ e :    ℕ) : ℝ)) + 1)
          ≤ 1 / (2 * 2 ^ e) + 1 / (2 * 2 ^ e) := add_le_add ha hb
        _ = 1 / 2 ^ e := by field_simp; ring

end w439130.v262029.w988133.v633830
