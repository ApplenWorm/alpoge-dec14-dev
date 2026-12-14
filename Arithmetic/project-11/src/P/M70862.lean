import P.M31974
import P.M30113

noncomputable section
open scoped ENNReal

namespace w403962.w820376.w057328

private theorem w971474 (p : ℕ) {s m l y t : ℕ} {x : ℝ≥0∞} (hx1 : x ≤ 1)
    (hx : x ^ p ^ m = 2⁻¹) (w352298 : y + 4 ≤ l) (i : Fin s) :
    2 ^ t * w506519.w234217 p (m := m) x
        (fun b => Finsupp.weight (w759676.w272743 p i) b + (y + 4) * p ^ m < l * p ^ m) ≤
      2 ^ (t * (l - y - 3)) *
        ∑' b : Fin s × Fin m →₀ ℕ, x ^ Finsupp.weight
            (fun v => w759676.w087422 p v + t * w759676.w272743 p i v) b := by
  obtain ⟨k, rfl⟩ : ∃ k, l = y + 4 + k := ⟨l - (y + 4), by omega⟩
  unfold w506519.w234217
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun b => ?_
  split_ifs with h
  · have hw : Finsupp.weight
      (fun v => w759676.w087422 p v + t * w759676.w272743 p i v) b =
        Finsupp.weight (w759676.w087422 p) b + t * Finsupp.weight (w759676.w272743 p i)
            b := by
      simp only [w506519.v551194, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun v _ => by ring
    have hd : Finsupp.weight (w759676.w272743 p i) b ≤ k * p ^ m := by
      have : Finsupp.weight (w759676.w272743 p i) b + (y + 4) * p ^ m < (y + 4) * p ^ m + k *
          p ^ m := by
        rw [← add_mul]; exact h
      omega
    have w354342 : y + 4 + k - y - 3 = k + 1 := by omega
    have w800715 : (1 : ℝ≥0∞) ≤ 2 ^ (t * k) * x ^ (t * Finsupp.weight (w759676.w272743 p i) b) :=
        by
      calc (1 : ℝ≥0∞) = 2 ^ (t * k) * x ^ (t * (k * p ^ m)) := by
            rw [show t * (k * p ^ m) = p ^ m * (t * k) by ring, pow_mul x, hx, ← mul_pow,
              ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
        _ ≤ 2 ^ (t * k) * x ^ (t * Finsupp.weight (w759676.w272743 p i) b) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one zero_le hx1 (Nat.mul_le_mul_left t hd)) zero_le
    rw [hw, pow_add, w354342, mul_add, mul_one, pow_add]
    calc (2 : ℝ≥0∞) ^ t * x ^ Finsupp.weight (w759676.w087422 p) b
        = 2 ^ t * x ^ Finsupp.weight (w759676.w087422 p) b * 1 := by rw [mul_one]
      _ ≤ 2 ^ t * x ^ Finsupp.weight (w759676.w087422 p) b *
            (2 ^ (t * k) * x ^ (t * Finsupp.weight (w759676.w272743 p i) b)) := by gcongr
      _ = 2 ^ (t * k) * 2 ^ t *
            (x ^ Finsupp.weight (w759676.w087422 p) b * x ^ (t * Finsupp.weight
                (w759676.w272743 p i) b)) := by ring
  · simp

private theorem w479977 (t n : ℕ) :
    t.factorial * ∏ j ∈ Finset.range n, (j + 1 + t) = (n + t).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, show n + 1 + t = n + t + 1 by ring,
      Nat.factorial_succ (n + t)]
    ring

private theorem w108099 (p : ℕ) [Fact p.Prime] {s n t : ℕ} (hnp : n + t ≤ p)
    {x : ℝ≥0∞}
    (hx1 : x < 1) (hx : x ^ p ^ (n + 1) = 2⁻¹) (i : Fin s) :
    ((n + t).factorial : ℝ≥0∞) *
        ∑' b : Fin s × Fin (n + 1) →₀ ℕ, x ^ Finsupp.weight
            (fun v => w759676.w087422 p v + t * w759676.w272743 p i v) b ≤
      4 * (t.factorial : ℝ≥0∞) * n.factorial *
        ∑' b : Fin s × Fin (n + 1) →₀ ℕ, x ^ Finsupp.weight (w759676.w087422 p) b := by
  rw [w506519.w363076, w506519.w363076]
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hf : ∀ v : Fin s × Fin (n + 1),
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then
        (((v.2 : ℕ) + 1 + t : ℕ) : ℝ≥0∞) * x ^ (((v.2 : ℕ) + 1 + t) * p ^ ((v.2 : ℕ) + 1)) else 1) *
        (1 - x ^ (w759676.w087422 p v + t * w759676.w272743 p i v))⁻¹ ≤
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then (((v.2 : ℕ) + 1 : ℕ) : ℝ≥0∞) else 1) *
        (1 - x ^ w759676.w087422 p v)⁻¹ := by
    intro v
    by_cases h : v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1
    · have hD : w759676.w272743 p i v = p ^ ((v.2 : ℕ) + 1) := ite_eq_left h.1
      have hW : w759676.w087422 p v = ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1) := rfl
      have hq : 0 < p ^ ((v.2 : ℕ) + 1) := pow_pos (by omega) _
      have hg := w548559.w604346 hx1 (α := ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1))
        (β := ((v.2 : ℕ) + 1 + t) * p ^ ((v.2 : ℕ) + 1)) (Nat.mul_pos (Nat.succ_pos _) hq)
        (Nat.mul_pos (by omega) hq)
      rw [ite_eq_left h, ite_eq_left h, hD, hW,
        show ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1) + t * p ^ ((v.2 : ℕ) + 1) =
          ((v.2 : ℕ) + 1 + t) * p ^ ((v.2 : ℕ) + 1) by ring]
      push_cast at hg ⊢
      have hp0 : (p : ℝ≥0∞) ^ ((v.2 : ℕ) + 1) ≠ 0 :=
        pow_ne_zero _ (by exact_mod_cast (by omega : p ≠ 0))
      have w167635 : (p : ℝ≥0∞) ^ ((v.2 : ℕ) + 1) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
      rw [← ENNReal.mul_le_mul_iff_right hp0 w167635]
      convert hg using 1 <;> ring
    · rw [ite_eq_right h, ite_eq_right h, one_mul, one_mul]
      exact ENNReal.inv_le_inv.2
        (tsub_le_tsub_left (pow_le_pow_of_le_one zero_le hx1.le (Nat.le_add_right _ _)) 1)
  set E := ∑ j ∈ Finset.range n, (j + 1 + t) * p ^ (j + 1) with w730890
  have hA : ∏ v : Fin s × Fin (n + 1), (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then
        (((v.2 : ℕ) + 1 + t : ℕ) : ℝ≥0∞) * x ^ (((v.2 : ℕ) + 1 + t) * p ^ ((v.2 : ℕ) + 1)) else 1) =
      ((∏ j ∈ Finset.range n, (j + 1 + t) : ℕ) : ℝ≥0∞) * x ^ E := by
    rw [w506519.w424164 i
        (fun j => ((j + 1 + t : ℕ) : ℝ≥0∞) * x ^ ((j + 1 + t) * p ^ (j + 1)))]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Nat.cast_prod]
  have hC : ∏ v : Fin s × Fin (n + 1),
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then (((v.2 : ℕ) + 1 : ℕ) : ℝ≥0∞) else 1) =
      (n.factorial : ℝ≥0∞) := by
    rw [w506519.w424164 i (fun j => ((j + 1 : ℕ) : ℝ≥0∞))]
    rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  have w728137 := Finset.prod_le_prod (fun v (_ : v ∈ Finset.univ) => hf v)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hA, hC] at w728137
  have hE : E ≤ 2 * p ^ (n + 1) := by
    calc E ≤ ∑ j ∈ Finset.range n, (n + t) * p ^ (j + 1) :=
          Finset.sum_le_sum fun j hj => Nat.mul_le_mul_right _ (by simp at hj; omega)
      _ = (n + t) * ∑ j ∈ Finset.range n, p ^ (j + 1) := by rw [Finset.mul_sum]
      _ ≤ (n + t) * (2 * p ^ n) := Nat.mul_le_mul_left _ (w506519.w926763 hp n)
      _ ≤ p * (2 * p ^ n) := Nat.mul_le_mul_right _ hnp
      _ = 2 * p ^ (n + 1) := by ring
  have hXE : (4⁻¹ : ℝ≥0∞) ≤ x ^ E := by
    calc (4⁻¹ : ℝ≥0∞) = x ^ (2 * p ^ (n + 1)) := by
          rw [mul_comm, pow_mul, hx, ← ENNReal.inv_pow]; norm_num
      _ ≤ x ^ E := pow_le_pow_of_le_one zero_le hx1.le hE
  set G := ∏ v : Fin s × Fin (n + 1), (1 - x ^ (w759676.w087422 p v + t * w759676.w272743
      p i v))⁻¹
  set P := ((∏ j ∈ Finset.range n, (j + 1 + t) : ℕ) : ℝ≥0∞)
  have hfac : ((n + t).factorial : ℝ≥0∞) = t.factorial * P := by
    rw [← w479977 t n, Nat.cast_mul]
  calc ((n + t).factorial : ℝ≥0∞) * G = t.factorial * (4 * (4⁻¹ * (P * G))) := by
        rw [hfac, ← mul_assoc 4, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul,
          mul_assoc]
    _ ≤ t.factorial * (4 * (x ^ E * (P * G))) := by gcongr
    _ = 4 * t.factorial * (P * x ^ E * G) := by ring
    _ ≤ 4 * t.factorial * (n.factorial * ∏ v : Fin s × Fin (n + 1), (1 - x ^ w759676.w087422 p
        v)⁻¹) := by
        gcongr
    _ = _ := by ring

private theorem w168177 {n l y : ℕ} (hn : n + 1 = 2 ^ l) (w352298 : y + 4 ≤ l) :
    2 ^ (2 ^ y * (l - y - 3)) * (2 ^ y).factorial * n.factorial ≤ 4 * (n + 2 ^ y).factorial := by
  have h1 : (2 ^ y).factorial ≤ 2 ^ (2 ^ y * y) := by
    calc (2 ^ y).factorial ≤ (2 ^ y) ^ 2 ^ y := Nat.factorial_le_pow _
      _ = 2 ^ (2 ^ y * y) := by rw [← pow_mul, mul_comm]
  have h2 : n.factorial * 2 ^ (2 ^ y * l) ≤ (n + 2 ^ y).factorial := by
    calc n.factorial * 2 ^ (2 ^ y * l) = n.factorial * (n + 1) ^ 2 ^ y := by
          rw [hn, ← pow_mul, mul_comm l]
      _ ≤ _ := Nat.factorial_mul_pow_le_factorial
  have h3 : 2 ^ (2 ^ y * (l - y - 3)) * 2 ^ (2 ^ y * y) ≤ 2 ^ (2 ^ y * l) := by
    rw [← pow_add, ← mul_add]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega))
  calc 2 ^ (2 ^ y * (l - y - 3)) * (2 ^ y).factorial * n.factorial
      ≤ 2 ^ (2 ^ y * (l - y - 3)) * 2 ^ (2 ^ y * y) * n.factorial := by gcongr
    _ ≤ 2 ^ (2 ^ y * l) * n.factorial := by gcongr
    _ = n.factorial * 2 ^ (2 ^ y * l) := mul_comm _ _
    _ ≤ (n + 2 ^ y).factorial := h2
    _ ≤ 4 * (n + 2 ^ y).factorial := by omega

theorem w008084 : w487246 := by
  unfold w487246
  intro p _ s l x hp _ hx1 hx i y
  rcases Nat.lt_or_ge l (y + 4) with w352298 | w352298
  · have h0 : w506519.w234217 p (m := 2 ^ l) x
        (fun b => Finsupp.weight (w759676.w272743 p i) b +
            (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) = 0 := by
      unfold w506519.w234217
      refine ENNReal.tsum_eq_zero.2 fun b => ite_eq_right fun h => ?_
      have : l * p ^ 2 ^ l ≤ (y + 4) * p ^ 2 ^ l := Nat.mul_le_mul_right _ w352298.le
      omega
    rw [h0, mul_zero]
    exact zero_le
  have w512847 : w506519.w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) =
      ∑' b : Fin s × Fin (2 ^ l) →₀ ℕ, x ^ Finsupp.weight (w759676.w087422 p) b := by
    simp [w506519.w234217]
  rw [w512847]
  have h1 := w971474 p (t := 2 ^ y) hx1.le hx w352298 i
  refine h1.trans ?_
  have w035596 : 2 ^ y ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ l = n + 1 :=
    ⟨2 ^ l - 1, (Nat.succ_pred_eq_of_pos (Nat.two_pow_pos l)).symm⟩
  rw [hn] at hx hp w035596 ⊢
  have h2 := w108099 p (t := 2 ^ y) (by omega) hx1 hx i
  have h3 := w168177 hn.symm w352298
  have w977972 : (2 : ℝ≥0∞) ^ (2 ^ y * (l - y - 3)) * (2 ^ y).factorial * n.factorial ≤
      4 * ((n + 2 ^ y).factorial : ℝ≥0∞) := by exact_mod_cast h3
  have hF0 : ((n + 2 ^ y).factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have w261015 : ((n + 2 ^ y).factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← ENNReal.mul_le_mul_iff_right hF0 w261015]
  set G := ∑' b : Fin s × Fin (n + 1) →₀ ℕ,
    x ^ Finsupp.weight (fun v => w759676.w087422 p v + 2 ^ y * w759676.w272743 p i v) b
  set Z := ∑' b : Fin s × Fin (n + 1) →₀ ℕ, x ^ Finsupp.weight (w759676.w087422 p) b
  calc ((n + 2 ^ y).factorial : ℝ≥0∞) * (2 ^ (2 ^ y * (l - y - 3)) * G)
      = 2 ^ (2 ^ y * (l - y - 3)) * (((n + 2 ^ y).factorial : ℝ≥0∞) * G) := by ring
    _ ≤ 2 ^ (2 ^ y * (l - y - 3)) * (4 * (2 ^ y).factorial * n.factorial * Z) := by gcongr
    _ = 4 * Z * (2 ^ (2 ^ y * (l - y - 3)) * (2 ^ y).factorial * n.factorial) := by ring
    _ ≤ 4 * Z * (4 * ((n + 2 ^ y).factorial : ℝ≥0∞)) := by gcongr
    _ = ((n + 2 ^ y).factorial : ℝ≥0∞) * (16 * Z) := by ring

end w403962.w820376.w057328
