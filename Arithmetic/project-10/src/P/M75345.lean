module
public import P.M17286
public import P.M74234
public import P.M86726
public import P.M63382
public import P.M15763
public import P.M72165
public import P.M47223

@[expose] public section

namespace w387988

open w351061 Real

private theorem w636706 {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K)
    (h : w481361 ε K) : w716492 ε K :=
  w913522 ε K hε hε' hK w065003
    (w282376 ε K hε hε' hK (w751923 ε K h))

private theorem w980737 {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K) {a b : ℕ}
    (hab : a ≤ b) :
    w707298 ε K a ≤ w707298 ε K b := by
  have he : 0 ≤ 1 / (2 * (1 - 5 * ε)) := by
    have : 0 < 2 * (1 - 5 * ε) := by linarith
    positivity
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have w859713 : (0 : ℝ) ≤ 36 * (a : ℝ) := by positivity
  unfold w707298
  gcongr

private theorem w055908 {ε K : ℝ} (hK : 1 ≤ K) {a : ℕ} (ha : 1 ≤ a) :
    0 < w707298 ε K a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have : 0 < K * (36 * (a : ℝ)) ^ (1 + ε) :=
    mul_pos (by linarith) (rpow_pos_of_pos (by positivity) _)
  unfold w707298
  positivity

private theorem w466370 {ε K : ℝ} (hε' : ε < 1 / 5) (hK : 1 ≤ K) (a : ℕ) :
    w707298 ε K a ^ 12 = 6 ^ 12 * (K * (36 * (a : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) := by
  have hX : 0 ≤ K * (36 * (a : ℝ)) ^ (1 + ε) :=
    mul_nonneg (by linarith) (rpow_nonneg (by positivity) _)
  have w713276 : (1 - 5 * ε) ≠ 0 := by linarith
  rw [w707298, mul_pow, ← rpow_natCast (_ ^ _), ← rpow_mul hX]
  congr 2
  push_cast
  field_simp
  ring

private theorem w467298 {ε K : ℝ} (hK : 1 ≤ K) {a : ℕ} (ha : 1 ≤ a) :
    log (w707298 ε K a) =
      log 6 + (log K + (1 + ε) * log (36 * (a : ℝ))) / (2 * (1 - 5 * ε)) := by
  have ha' : (0 : ℝ) < 36 * a := by
    have : (0 : ℝ) < a := by exact_mod_cast ha
    positivity
  have hK0 : 0 < K := by linarith
  have hX : 0 < K * (36 * (a : ℝ)) ^ (1 + ε) := mul_pos hK0 (rpow_pos_of_pos ha' _)
  rw [w707298, log_mul (by norm_num) (rpow_pos_of_pos hX _).ne', log_rpow hX,
    log_mul hK0.ne' (rpow_pos_of_pos ha' _).ne', log_rpow ha']
  ring

theorem w689739 : w335321 := by
  intro hT hD ε K hε hε' hK w188020 W hΔ w159613 N hN
  obtain ⟨hN1, hdvd⟩ := hT W hΔ w159613
  rw [← hN] at hN1 hdvd
  have w187204 : w445573 W ≤ N := Nat.le_of_dvd (by omega) hdvd
  have w038255 : 1 ≤ w445573 W := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hmono := w980737 hε hε' hK w187204
  have hS0 : 0 ≤ w707298 ε K (w445573 W) := (w055908 hK w038255).le
  have w712974 : ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤
      w707298 ε K N ^ 12 := by
    refine ((w636706 hε hε' hK w188020) W hΔ w159613).trans ?_
    rw [← w466370 hε' hK]
    exact pow_le_pow_left₀ hS0 hmono 12
  refine ⟨w712974, ?_, ?_⟩
  · refine (w022911 ε K hε hε' hK w188020 W hΔ w159613).trans ?_
    rw [← w467298 hK w038255]
    exact log_le_log (w055908 hK w038255) hmono
  · intro k hk
    have w619914 : 0 ≤ w707298 ε K N := hS0.trans hmono
    have w508389 : (W.Δ.natAbs : ℝ) ≤ w707298 ε K N ^ 12 := by
      refine le_trans ?_ w712974
      rw [Nat.cast_natAbs]
      push_cast
      have h0 : (0 : ℝ) ≤ |(W.Δ : ℝ)| := abs_nonneg _
      exact le_trans (by linarith) (le_max_right _ _)
    calc (w283458 W : ℝ) ≤ (W.Δ.natAbs.divisors.card : ℝ) := by
          exact_mod_cast (hD W hΔ w159613).2
      _ ≤ ((2 * k) ^ 2 ^ k : ℕ) * (W.Δ.natAbs : ℝ) ^ (1 / (k : ℝ)) :=
          w564066 k _ hk
      _ ≤ ((2 * k) ^ 2 ^ k : ℕ) * (w707298 ε K N ^ 12) ^ (1 / (k : ℝ)) := by
          gcongr
      _ = (2 * k) ^ 2 ^ k * w707298 ε K N ^ (12 / k : ℝ) := by
          rw [← rpow_natCast (w707298 ε K N), ← rpow_mul w619914]
          push_cast
          ring_nf

end w387988
