module
public import P.M08549

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w883580.Field.v690086.w020183

theorem w276046 (q₀ : Nat.Primes) {R : ℕ} {T X W V d β : ℝ} {M : ℕ} (hR : 0 < R)
    (hT : 1 ≤ T) (hq₀ : ((q₀ : ℕ) : ℝ) ≤ T) (hX : 1 ≤ X) (hW : 0 ≤ W) (hV : 1 ≤ V) (hd : 1 ≤ d) (hβ : 1 ≤ β)
    (hM : (T * X) ^ (4 * R + 1) * (W + 1) * (V + 4 * d * β) ≤ (M : ℝ)) :
    ∃ e R' B₀ : ℕ, 1 ≤ e ∧ 0 < R' ∧ 0 < B₀ ∧ (q₀ : ℕ) ^ e ∣ B₀ ∧
      X ≤ (((q₀ : ℕ) ^ e : ℕ) : ℝ) ∧ (((q₀ : ℕ) ^ e : ℕ) : ℝ) ≤ T * X ∧
      W ≤ (((q₀ : ℕ) ^ (2 * e * R) * R' : ℕ) : ℝ) ∧
      V * (((q₀ : ℕ) ^ (2 * e * R) * R' : ℕ) : ℝ) ≤ (B₀ : ℝ) ∧
      (q₀ : ℕ) ^ (2 * e * R) * B₀ ≤ M ∧
      4 * d * β * ((M : ℝ) - (((q₀ : ℕ) ^ (2 * e * R) * B₀ : ℕ) : ℝ)) ≤ (M : ℝ) := by
  classical
  set q : ℕ := (q₀ : ℕ) with w072005
  have w423175 : 2 ≤ q := q₀.2.two_le
  have w094685 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hex : ∃ e : ℕ, 1 ≤ e ∧ X ≤ (q : ℝ) ^ e := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt X w094685
    exact ⟨n + 1, by omega, hn.le.trans (pow_le_pow_right₀ w094685.le (by omega))⟩
  obtain ⟨e, ⟨he1, w815779⟩, w159613⟩ : ∃ e : ℕ, (1 ≤ e ∧ X ≤ (q : ℝ) ^ e) ∧
      ∀ m < e, ¬ (1 ≤ m ∧ X ≤ (q : ℝ) ^ m) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have w554743 : 1 ≤ T * X := one_le_mul_of_one_le_of_one_le hT hX
  have w583260 : 0 ≤ T * X := by linarith
  have w070823 : (q : ℝ) ^ e ≤ T * X := by
    rcases Nat.lt_or_ge e 2 with h | h
    · have he : e = 1 := by omega
      rw [he, pow_one]
      nlinarith
    · have hlt : (q : ℝ) ^ (e - 1) < X := by
        by_contra hc
        exact w159613 (e - 1) (by omega) ⟨by omega, not_lt.mp hc⟩
      have hsplit : (q : ℝ) ^ e = (q : ℝ) * (q : ℝ) ^ (e - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [hsplit]
      exact mul_le_mul hq₀ hlt.le (by positivity) (by linarith)
  have hu1 : (1 : ℝ) ≤ (q : ℝ) ^ e := hX.trans w815779
  have hSR : (q : ℝ) ^ (2 * e * R) = ((q : ℝ) ^ e) ^ (2 * R) := by
    rw [← pow_mul]
    congr 1
    ring
  have hS1 : (1 : ℝ) ≤ (q : ℝ) ^ (2 * e * R) := by
    rw [hSR]
    exact one_le_pow₀ hu1
  have hSP : (q : ℝ) ^ (2 * e * R) ≤ (T * X) ^ (2 * R) := by
    rw [hSR]
    exact pow_le_pow_left₀ (by linarith) w070823 _
  obtain ⟨R', w152396, w703877, w892825⟩ : ∃ R' : ℕ, 0 < R' ∧ W ≤ (R' : ℝ) ∧ (R' : ℝ) ≤ W + 1 := by
    refine ⟨max 1 ⌈W⌉₊, by omega, ?_, ?_⟩
    · exact (Nat.le_ceil W).trans (by exact_mod_cast le_max_right _ _)
    · rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith) (Nat.ceil_lt_add_one hW).le
  obtain ⟨k, r, w151328, hr⟩ : ∃ k r : ℕ, M = q ^ (2 * e * R) * q ^ e * k + r ∧
      r < q ^ (2 * e * R) * q ^ e :=
    ⟨M / (q ^ (2 * e * R) * q ^ e), M % (q ^ (2 * e * R) * q ^ e),
      (Nat.div_add_mod _ _).symm, Nat.mod_lt _ (by positivity)⟩
  have w126389 : (M : ℝ) = (q : ℝ) ^ (2 * e * R) * (q : ℝ) ^ e * (k : ℝ) + (r : ℝ) := by
    rw [w151328]
    push_cast
    ring
  have hrR : (r : ℝ) < (q : ℝ) ^ (2 * e * R) * (q : ℝ) ^ e := by exact_mod_cast hr
  have hV0 : 0 ≤ V := by linarith
  have w513716 : (0 : ℝ) ≤ R' := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ (q : ℝ) ^ (2 * e * R) := by linarith
  have w307765 : (0 : ℝ) ≤ (T * X) ^ (2 * R) := pow_nonneg w583260 _
  have hPa : (T * X) ^ (2 * R) * (T * X) ^ (2 * R) ≤ (T * X) ^ (4 * R + 1) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ w554743 (by omega)
  have hPb : (T * X) ^ (2 * R) * (T * X) ≤ (T * X) ^ (4 * R + 1) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ w554743 (by omega)
  have hP0 : (0 : ℝ) ≤ (T * X) ^ (4 * R + 1) := pow_nonneg w583260 _
  have hA : (q : ℝ) ^ (2 * e * R) * (V * ((q : ℝ) ^ (2 * e * R) * R')) ≤
      (T * X) ^ (4 * R + 1) * (W + 1) * V := by
    calc (q : ℝ) ^ (2 * e * R) * (V * ((q : ℝ) ^ (2 * e * R) * R'))
        = V * (((q : ℝ) ^ (2 * e * R) * (q : ℝ) ^ (2 * e * R)) * R') := by ring
      _ ≤ V * (((T * X) ^ (2 * R) * (T * X) ^ (2 * R)) * (W + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul hSP hSP hS0 w307765) w892825 w513716 (mul_nonneg w307765 w307765)) hV0
      _ ≤ V * ((T * X) ^ (4 * R + 1) * (W + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPa (by linarith)) hV0
      _ = (T * X) ^ (4 * R + 1) * (W + 1) * V := by ring
  have w240064 : (q : ℝ) ^ (2 * e * R) * (q : ℝ) ^ e ≤ (T * X) ^ (4 * R + 1) :=
    (mul_le_mul hSP w070823 (by linarith) w307765).trans hPb
  have hdb : (1 : ℝ) ≤ 4 * d * β := by nlinarith
  have hB : (q : ℝ) ^ (2 * e * R) * (q : ℝ) ^ e ≤ (T * X) ^ (4 * R + 1) * (W + 1) * (4 * d * β) := by
    have h1 : (1 : ℝ) ≤ (W + 1) * (4 * d * β) := by nlinarith
    calc (q : ℝ) ^ (2 * e * R) * (q : ℝ) ^ e ≤ (T * X) ^ (4 * R + 1) * 1 := by linarith
      _ ≤ (T * X) ^ (4 * R + 1) * ((W + 1) * (4 * d * β)) := mul_le_mul_of_nonneg_left h1 hP0
      _ = _ := by ring
  have w354342 : (T * X) ^ (4 * R + 1) * (W + 1) * (V + 4 * d * β) =
      (T * X) ^ (4 * R + 1) * (W + 1) * V + (T * X) ^ (4 * R + 1) * (W + 1) * (4 * d * β) := by ring
  have w376869 : V * ((q : ℝ) ^ (2 * e * R) * R') ≤ (q : ℝ) ^ e * k := by
    have w871604 : (0 : ℝ) < (q : ℝ) ^ (2 * e * R) := by linarith
    refine le_of_mul_le_mul_left ?_ w871604
    nlinarith
  have w954179 : (1 : ℝ) ≤ V * ((q : ℝ) ^ (2 * e * R) * R') := by
    have h1 : (1 : ℝ) ≤ (R' : ℝ) := by exact_mod_cast w152396
    have h2 : (1 : ℝ) ≤ (q : ℝ) ^ (2 * e * R) * R' := one_le_mul_of_one_le_of_one_le hS1 h1
    exact one_le_mul_of_one_le_of_one_le hV h2
  refine ⟨e, R', q ^ e * k, he1, w152396, ?_, dvd_mul_right _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : (0 : ℝ) < ((q ^ e * k : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h0
  · push_cast; exact w815779
  · push_cast; exact w070823
  · push_cast
    have h1 : (1 : ℝ) ≤ (R' : ℝ) := by exact_mod_cast w152396
    nlinarith
  · push_cast; exact w376869
  · rw [w151328, ← mul_assoc]
    exact Nat.le_add_right _ _
  · push_cast
    have h4 : 4 * d * β * (r : ℝ) ≤ 4 * d * β * ((q : ℝ) ^ (2 * e * R) * (q : ℝ) ^ e) :=
      mul_le_mul_of_nonneg_left hrR.le (by linarith)
    have w570355 : 0 ≤ (T * X) ^ (4 * R + 1) * (W + 1) * V :=
      mul_nonneg (mul_nonneg hP0 (by linarith)) hV0
    have hdiff : (M : ℝ) - (q : ℝ) ^ (2 * e * R) * ((q : ℝ) ^ e * k) = r := by
      rw [w126389]; ring
    have h5 : 4 * d * β * ((q : ℝ) ^ (2 * e * R) * (q : ℝ) ^ e) ≤ 4 * d * β * (T * X) ^ (4 * R + 1) :=
      mul_le_mul_of_nonneg_left w240064 (by linarith)
    have w911673 : 4 * d * β * (T * X) ^ (4 * R + 1) ≤ (T * X) ^ (4 * R + 1) * (W + 1) * (4 * d * β) := by
      have h7 : 0 ≤ 4 * d * β * (T * X) ^ (4 * R + 1) := mul_nonneg (by linarith) hP0
      nlinarith
    rw [hdiff]
    linarith

end w883580.Field.v690086.w020183
