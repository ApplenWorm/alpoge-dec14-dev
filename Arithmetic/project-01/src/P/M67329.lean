module

public import P.M76377

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace w606751.w153885

open Matrix

theorem w625921 {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) :
    (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) := by
  rw [show U.map ((↑) : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix U from rfl, ← RingHom.map_det]
  rfl

theorem w440007 {g : ℕ} {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) (Y : Matrix (Fin g) (Fin g) ℝ) :
    (congr U Y).det = Y.det := by
  have h : (U.det : ℝ) * U.det = 1 := by
    rcases Int.isUnit_iff.mp hU with h | h <;> rw [h] <;> norm_num
  rw [congr, det_mul, det_mul, det_transpose, w625921]
  calc (U.det : ℝ) * Y.det * U.det = ((U.det : ℝ) * U.det) * Y.det := by ring
    _ = Y.det := by rw [h, one_mul]

theorem w659556 {g : ℕ} {d : Fin g → ℝ} (hd : ∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) :
    ∀ n : ℕ, ∀ k i : Fin g, (k : ℕ) + n = i → d k ≤ 2 ^ n * d i := by
  intro n
  induction n with
  | zero =>
    intro k i h
    have : k = i := Fin.ext (by simpa using h)
    simp [this]
  | succ n ih =>
    intro k i h
    have w578897 : (k : ℕ) + 1 < g := by have := i.isLt; omega
    set k' : Fin g := ⟨(k : ℕ) + 1, w578897⟩
    have h1 := hd k k' rfl
    have h2 := ih k' i (by simp [k']; omega)
    calc d k ≤ 2 * d k' := h1
      _ ≤ 2 * (2 ^ n * d i) := by linarith
      _ = 2 ^ (n + 1) * d i := by ring

theorem w645970 (h : w725713) {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      w654764 U Y ≤ (((g : ℝ) + 1) * 2 ^ g) ^ g * Y.det := by
  obtain ⟨U, hU, N, d, hN1, w595136, w807147, w579870, w469865, hc⟩ := h g Y hY
  refine ⟨U, hU, ?_⟩
  have hentry : ∀ i, congr U Y i i = ∑ k, N k i ^ 2 * d k := by
    intro i
    rw [hc, mul_apply]
    simp only [mul_diagonal, transpose_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have w220495 : ∀ i k, N k i ^ 2 * d k ≤ 2 ^ g * d i := by
    intro i k
    rcases lt_or_ge i k with hik | hki
    · rw [w595136 k i hik]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      exact mul_nonneg (by positivity) (w579870 i).le
    · have hsq : N k i ^ 2 ≤ 1 := by
        rcases eq_or_lt_of_le hki with w214820 | hlt
        · rw [w214820, hN1]; norm_num
        · have := w807147 k i hlt
          have h0 : 0 ≤ |N k i| := abs_nonneg _
          rw [← sq_abs]; nlinarith
      have hch := w659556 w469865 ((i : ℕ) - k) k i (by have : (k : ℕ) ≤ i := hki; omega)
      have w462571 : (2 : ℝ) ^ ((i : ℕ) - k) ≤ 2 ^ g :=
        pow_le_pow_right₀ (by norm_num) (by have := i.isLt; omega)
      have hdk := (w579870 k).le
      calc N k i ^ 2 * d k ≤ 1 * d k := mul_le_mul_of_nonneg_right hsq hdk
        _ ≤ 2 ^ ((i : ℕ) - k) * d i := by linarith
        _ ≤ 2 ^ g * d i := mul_le_mul_of_nonneg_right w462571 (w579870 i).le
  have hdiag : ∀ i, congr U Y i i ≤ ((g : ℝ) + 1) * 2 ^ g * d i := by
    intro i
    rw [hentry]
    calc ∑ k, N k i ^ 2 * d k ≤ ∑ _k : Fin g, 2 ^ g * d i := Finset.sum_le_sum fun k _ => w220495 i k
      _ = (g : ℝ) * (2 ^ g * d i) := by simp
      _ ≤ ((g : ℝ) + 1) * 2 ^ g * d i := by
        have : 0 ≤ 2 ^ g * d i := mul_nonneg (by positivity) (w579870 i).le
        nlinarith
  have w342205 : N.det = 1 := by
    rw [det_of_isUpperTriangular (fun i j hij => w595136 i j hij)]
    simp [hN1]
  have w557112 : Y.det = ∏ i, d i := by
    rw [← w440007 hU Y, hc, det_mul, det_mul, det_transpose, w342205, det_diagonal]
    ring
  rw [w654764, w557112]
  calc ∏ i, congr U Y i i ≤ ∏ i, (((g : ℝ) + 1) * 2 ^ g * d i) :=
        Finset.prod_le_prod₀ (fun i _ => (v926202 hY hU i).le) (fun i _ => hdiag i)
    _ = (((g : ℝ) + 1) * 2 ^ g) ^ g * ∏ i, d i := by
        rw [Finset.prod_mul_distrib]; simp

end w606751.w153885
