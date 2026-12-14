module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace w920300.v468098.v426013.w143270

theorem w265185 {β w050332 B C' x Y : ℝ} {n r G' eq eq₁ w : ℕ} (hβ : 0 < β) (w614353 : 0 < w050332)
    (hPL : 3 * |B| + |C'| + w050332 + 300 / β + 30 ≤ Real.log x) (w229907 : 10 ^ 4 ≤ Real.log x)
    (hn : 1 ≤ n) (hrn : r ≤ n) (hw : (w : ℝ) ≤ 60 * n / β + 1) (hG : (G' : ℝ) ≤ |C'| * Real.log x)
    (heq : (n : ℝ) * Real.log x ^ 3 / 2 ≤ eq) (w221230 : eq₁ ≤ eq) (w386024 : (eq : ℝ) - eq₁ ≤ w050332 * n)
    (hY : Real.log Y ≤ B * Real.log x) :
    3 * (n : ℝ) * Real.log Y + (w050332 + 20) * n + 4 * w ≤ eq * Real.log 2 ∧
      6 * n + (G' + 1) * r + 3 * n ≤ eq₁ - 3 * w - 9 * n ∧
      3 * (n : ℝ) * Real.log Y + n ≤ ((eq₁ - 3 * w - 9 * n : ℕ) : ℝ) * Real.log 2 := by
  set L := Real.log x
  have w055743 : 0 ≤ 300 / β := by positivity
  have w674354 := abs_nonneg B
  have w775492 := abs_nonneg C'
  have w262360 : (0 : ℝ) < L := by linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have w143865 : (0 : ℝ) ≤ n := by linarith
  have w753805 : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have w736210 : (0 : ℝ) ≤ G' := Nat.cast_nonneg G'
  have w979414 : (0 : ℝ) ≤ eq := Nat.cast_nonneg eq
  have hw' : (w : ℝ) ≤ n * L / 5 + n := by
    have h1 : 60 * (n : ℝ) / β = n * (300 / β) / 5 := by ring
    have h2 : (n : ℝ) * (300 / β) ≤ n * L := mul_le_mul_of_nonneg_left (by linarith) w143865
    linarith
  have e1 : (n : ℝ) * 10 ^ 4 ≤ n * L := mul_le_mul_of_nonneg_left w229907 w143865
  have e2 : (n : ℝ) * (L * 10 ^ 4) ≤ n * (L * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w229907 w262360.le) w143865
  have w694113 : (n : ℝ) * (L * L * 10 ^ 4) ≤ n * (L * L * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w229907 (by positivity)) w143865
  have w981415 : (n : ℝ) * Real.log Y ≤ n * (|B| * L) := by
    apply mul_le_mul_of_nonneg_left _ w143865
    exact hY.trans (mul_le_mul_of_nonneg_right (le_abs_self B) w262360.le)
  have hnB : (n : ℝ) * (L * (3 * |B|)) ≤ n * (L * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) w262360.le) w143865
  have w724882 : (n : ℝ) * w050332 ≤ n * L := mul_le_mul_of_nonneg_left (by linarith) w143865
  have w141982 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    linarith
  have w640100 : (eq : ℝ) * (1 / 2) ≤ eq * Real.log 2 := mul_le_mul_of_nonneg_left w141982 w979414
  have ha : 3 * (n : ℝ) * Real.log Y + (w050332 + 20) * n + 4 * w ≤ eq * Real.log 2 := by
    linarith
  have w793207 : ((G' : ℝ) + 1) * r ≤ (|C'| * L + 1) * n :=
    mul_le_mul (by linarith) w753805 hr0 (by positivity)
  have w929843 : (n : ℝ) * (L * |C'|) ≤ n * (L * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) w262360.le) w143865
  have w688553 : (6 * n + (G' + 1) * r + 3 * n + (3 * w + 9 * n) : ℝ) ≤ eq₁ := by
    linarith
  have w083233 : 6 * n + (G' + 1) * r + 3 * n + (3 * w + 9 * n) ≤ eq₁ := by exact_mod_cast w688553
  have hle : 3 * w + 9 * n ≤ eq₁ := le_trans (Nat.le_add_left _ _) w083233
  have hb : 6 * n + (G' + 1) * r + 3 * n ≤ eq₁ - 3 * w - 9 * n := by
    rw [Nat.sub_sub]
    exact Nat.le_sub_of_add_le w083233
  have hcast : ((eq₁ - 3 * w - 9 * n : ℕ) : ℝ) = eq₁ - (3 * w + 9 * n) := by
    rw [Nat.sub_sub, Nat.cast_sub hle]
    push_cast
    ring
  have hle' : (3 * w + 9 * n : ℝ) ≤ eq₁ := by exact_mod_cast hle
  have hD0 : (0 : ℝ) ≤ eq₁ - (3 * w + 9 * n) := by linarith
  have hD : ((eq₁ : ℝ) - (3 * w + 9 * n)) * (1 / 2) ≤ (eq₁ - (3 * w + 9 * n)) * Real.log 2 :=
    mul_le_mul_of_nonneg_left w141982 hD0
  refine ⟨ha, hb, ?_⟩
  rw [hcast]
  linarith

end w920300.v468098.v426013.w143270
