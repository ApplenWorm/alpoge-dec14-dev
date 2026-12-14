module
public import P.M67458

@[expose] public section

noncomputable section

namespace w439130.v447140.v804606

open Finset

private theorem w530259 (R : ℕ) {x : ℂ} (hx : x ≠ 0) :
    ((2 + x + x⁻¹) / 4) ^ R =
      ∑ i ∈ range (2 * R + 1), ((2 * R).choose i / 4 ^ R : ℂ) * x ^ ((i : ℤ) - R) := by
  have h1 : (2 + x + x⁻¹) / 4 = x⁻¹ * (x + 1) ^ 2 / 4 := by
    field_simp
    ring
  rw [h1, div_pow, mul_pow, ← pow_mul, add_pow, mul_sum, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [one_pow, mul_one, zpow_sub₀ hx, zpow_natCast, zpow_natCast, inv_pow]
  ring

private theorem w155541 {n : ℕ} (ν z : Fin n → ℂ) (m : ℕ) (c : Fin n → ℤ) :
    w337575 (fun j => ν j ^ m * (z j)⁻¹) c =
      w337575 ν c ^ m * (w337575 z c)⁻¹ := by
  rw [w337575, w337575, w337575, ← prod_pow, ← prod_inv_distrib,
    ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [mul_zpow, inv_zpow]
  congr 1
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

private theorem w028474 {n : ℕ} {x : Fin n → ℂ} (hx : w069693 x)
    (c : Fin n → ℤ) : ‖w337575 x c‖ = 1 := by
  simp [w337575, norm_prod, norm_zpow, hx _]

private theorem w672600 {x : ℂ} (hx : ‖x‖ = 1) :
    (2 + x + x⁻¹) / 4 = (((1 + x.re) / 2 : ℝ) : ℂ) := by
  rw [Complex.inv_eq_conj hx, add_assoc, Complex.add_conj]
  push_cast
  ring

private theorem w620977 {x : ℂ} (hx : ‖x‖ = 1) :
    (1 + x.re) / 2 = 1 - ‖x - 1‖ ^ 2 / 4 := by
  have h1 : x.re * x.re + x.im * x.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hx, one_pow]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  linear_combination (1 / 4 : ℝ) * h1

private theorem w200179 {n : ℕ} {x : Fin n → ℂ} (hx : w069693 x) {k : ℕ}
    (R : ℕ) {j : Fin n} (hj : 1 / (k : ℝ) ≤ ‖x j - 1‖) :
    (∏ i, ((2 + x i + (x i)⁻¹) / 4) ^ R).re ≤ (1 - 1 / (4 * (k : ℝ) ^ 2)) ^ R := by
  have hbase : ∀ i, ((2 + x i + (x i)⁻¹) / 4) ^ R = ((((1 + (x i).re) / 2) ^ R : ℝ) : ℂ) := by
    intro i
    rw [w672600 (hx i), ← Complex.ofReal_pow]
  simp only [hbase]
  rw [← Complex.ofReal_prod, Complex.ofReal_re]
  have w795422 : ∀ i, |(x i).re| ≤ 1 := fun i => (Complex.abs_re_le_norm (x i)).trans (hx i).le
  have h0 : ∀ i, 0 ≤ (1 + (x i).re) / 2 := fun i => by
    linarith [neg_abs_le (x i).re, w795422 i]
  have h1 : ∀ i, (1 + (x i).re) / 2 ≤ 1 := fun i => by
    linarith [le_abs_self (x i).re, w795422 i]
  rw [← mul_prod_erase univ _ (mem_univ j)]
  have w220781 : ∏ i ∈ univ.erase j, ((1 + (x i).re) / 2) ^ R ≤ 1 :=
    prod_le_one₀ (fun i _ => pow_nonneg (h0 i) _) (fun i _ => pow_le_one₀ (h0 i) (h1 i))
  have w061180 : (1 + (x j).re) / 2 ≤ 1 - 1 / (4 * (k : ℝ) ^ 2) := by
    rw [w620977 (hx j)]
    have h2 : (1 / (k : ℝ)) ^ 2 ≤ ‖x j - 1‖ ^ 2 := pow_le_pow_left₀ (by positivity) hj 2
    have h3 : 1 / (4 * (k : ℝ) ^ 2) = (1 / (k : ℝ)) ^ 2 / 4 := by ring
    linarith
  refine (mul_le_mul_of_nonneg_left w220781 (pow_nonneg (h0 j) _)).trans ?_
  rw [mul_one]
  exact pow_le_pow_left₀ (h0 j) w061180 R

private theorem w622717 {t : ℕ} (ht : 1 ≤ t) :
    32 * (t : ℝ) ^ 2 + 1 ≤ Real.exp (4 * t) := by
  have he : (53 : ℝ) ≤ Real.exp 4 := by
    have h1 := Real.exp_one_gt_d9
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have w353514 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith
    rw [h4]
    calc (53 : ℝ) ≤ 2.7 ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) w353514 4
  induction t, ht using Nat.le_induction with
  | base =>
    norm_num
    linarith
  | succ m hm ih =>
    have hsplit : Real.exp (4 * ((m + 1 : ℕ) : ℝ)) = Real.exp (4 * m) * Real.exp 4 := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hsplit]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have w728137 : (32 * (m : ℝ) ^ 2 + 1) * 53 ≤ Real.exp (4 * m) * Real.exp 4 :=
      mul_le_mul ih he (by norm_num) (Real.exp_pos _).le
    push_cast
    nlinarith

private theorem w963984 {n k : ℕ} (hk : 0 < k) :
    (1 - 1 / (4 * (k : ℝ) ^ 2)) ^ w496017 n k ≤
      1 / (2 * (2 * (w496017 n k : ℝ) + 1) ^ n) := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = (n + 1) * k ^ 2 := ⟨_, rfl⟩
  have w038255 : 1 ≤ t := by
    rw [ht]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR : (w496017 n k : ℝ) = 16 * ((n : ℝ) + 1) ^ 2 * (k : ℝ) ^ 4 := by
    unfold w496017
    push_cast
    ring
  have w733085 : (t : ℝ) = ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
    rw [ht]
    push_cast
    ring
  have w307251 : 2 * (w496017 n k : ℝ) + 1 = 32 * (t : ℝ) ^ 2 + 1 := by
    rw [hR, w733085]
    ring
  have hE := w622717 w038255
  have ha : 1 / (4 * (k : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have w586911 : (1 - 1 / (4 * (k : ℝ) ^ 2)) ^ w496017 n k ≤
      Real.exp (-(4 * ((n : ℝ) + 1) * t)) := by
    calc (1 - 1 / (4 * (k : ℝ) ^ 2)) ^ w496017 n k
        ≤ Real.exp (-(1 / (4 * (k : ℝ) ^ 2))) ^ w496017 n k :=
          pow_le_pow_left₀ (by linarith)
            (by linarith [Real.add_one_le_exp (-(1 / (4 * (k : ℝ) ^ 2)))]) _
      _ = Real.exp (-(4 * ((n : ℝ) + 1) * t)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          rw [hR, w733085]
          field_simp
          ring
  have w651658 : 2 * (2 * (w496017 n k : ℝ) + 1) ^ n ≤ Real.exp (4 * ((n : ℝ) + 1) * t) := by
    rw [w307251]
    have ht' : (1 : ℝ) ≤ t := by exact_mod_cast w038255
    have h2 : (2 : ℝ) ≤ Real.exp (4 * t) := by nlinarith
    have hsplit : Real.exp (4 * ((n : ℝ) + 1) * t) = Real.exp (4 * t) * Real.exp (4 * t) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    rw [hsplit]
    exact mul_le_mul h2 (pow_le_pow_left₀ (by positivity) hE n) (by positivity) (by positivity)
  calc (1 - 1 / (4 * (k : ℝ) ^ 2)) ^ w496017 n k
      ≤ Real.exp (-(4 * ((n : ℝ) + 1) * t)) := w586911
    _ = 1 / Real.exp (4 * ((n : ℝ) + 1) * t) := by rw [Real.exp_neg, one_div]
    _ ≤ 1 / (2 * (2 * (w496017 n k : ℝ) + 1) ^ n) :=
        one_div_le_one_div_of_le (by positivity) w651658

private theorem w282101 (n R : ℕ) :
    1 / (2 * (R : ℝ) + 1) ^ n ≤ (((2 * R).choose R : ℝ) / 4 ^ R) ^ n := by
  rw [one_div, ← inv_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ n
  have h := Nat.four_pow_le_two_mul_add_one_mul_centralBinom R
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  have h' : (4 : ℝ) ^ R ≤ (2 * (R : ℝ) + 1) * ((2 * R).choose R : ℝ) := by exact_mod_cast h
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem w518086 : w068704 := by
  intro n ν z hν hz hrel k κ hk hκ w328243 N₀
  by_contra hcon
  push Not at hcon
  have w421684 := w963984 (n := n) hk
  obtain ⟨R, hR⟩ : ∃ R, w496017 n k = R := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, w850194 n k κ = W := ⟨_, rfl⟩
  have w292249 : (W : ℝ) = 4 * κ * (2 * (R : ℝ) + 1) ^ n + 1 := by
    rw [← hW, ← hR]
    unfold w850194
    push_cast
    ring
  rw [hR] at w328243 w421684
  rw [hW] at hcon
  have w333658 : ∀ j, z j ≠ 0 := fun j h => by
    have := hz j
    rw [h, norm_zero] at this
    exact zero_ne_one this
  let x : ℕ → Fin n → ℂ := fun q j => ν j ^ (N₀ + q) * (z j)⁻¹
  have w254762 : ∀ q, w069693 (x q) := fun q j => by
    simp [x, norm_pow, norm_inv, hν j, hz j]
  have hx0 : ∀ q j, x q j ≠ 0 := fun q j h => by
    have := w254762 q j
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have w965006 : ∀ q < W, ∃ j, 1 / (k : ℝ) ≤ ‖x q j - 1‖ := by
    intro q hq
    obtain ⟨j, hj⟩ := hcon (N₀ + q) (Nat.le_add_right _ _) (by omega)
    refine ⟨j, ?_⟩
    have w759487 : ν j ^ (N₀ + q) - z j = z j * (x q j - 1) := by
      simp only [x]
      rw [mul_sub, mul_one, mul_left_comm, mul_inv_cancel₀ (w333658 j), mul_one]
    rw [w759487, norm_mul, hz j, one_mul] at hj
    exact hj
  let F : (Fin n → ℂ) → ℂ := fun y => ∏ j, ((2 + y j + (y j)⁻¹) / 4) ^ R
  have w974735 : ∀ q < W, (F (x q)).re ≤ (1 - 1 / (4 * (k : ℝ) ^ 2)) ^ R := fun q hq => by
    obtain ⟨j, hj⟩ := w965006 q hq
    exact w200179 (w254762 q) R hj
  let P := Fintype.piFinset (fun _ : Fin n => range (2 * R + 1))
  let A : (Fin n → ℕ) → ℝ := fun p => ∏ j, ((2 * R).choose (p j) : ℝ) / 4 ^ R
  let c : (Fin n → ℕ) → Fin n → ℤ := fun p j => (p j : ℤ) - R
  have hA : ∀ p, 0 ≤ A p := fun p => prod_nonneg fun j _ => by positivity
  have w354342 : ∀ y : Fin n → ℂ, (∀ j, y j ≠ 0) →
      F y = ∑ p ∈ P, (A p : ℂ) * w337575 y (c p) := by
    intro y hy
    have h1 : F y = ∏ j, ∑ i ∈ range (2 * R + 1),
        ((2 * R).choose i / 4 ^ R : ℂ) * y j ^ ((i : ℤ) - R) :=
      prod_congr rfl fun j _ => w530259 R (hy j)
    rw [h1, prod_univ_sum]
    refine sum_congr rfl fun p _ => ?_
    simp only [A, c, w337575, prod_mul_distrib]
    push_cast
    rfl
  have w959942 : ∑ p ∈ P, A p = 1 := by
    have h := w354342 (fun _ => 1) (fun _ => one_ne_zero)
    simp only [F, w337575, one_zpow, prod_const_one, mul_one] at h
    norm_num at h
    exact_mod_cast h.symm
  let T : (Fin n → ℕ) → ℂ := fun p =>
    (A p : ℂ) * (w337575 z (c p))⁻¹ * ∑ q ∈ range W, w337575 ν (c p) ^ (N₀ + q)
  have hS : ∑ q ∈ range W, F (x q) = ∑ p ∈ P, T p := by
    rw [sum_congr rfl fun q _ => w354342 (x q) (hx0 q), sum_comm]
    refine sum_congr rfl fun p _ => ?_
    simp only [T, mul_sum]
    refine sum_congr rfl fun q _ => ?_
    simp only [x, w155541]
    ring
  have w220495 : ∀ p ∈ P, -(2 * κ * A p) ≤ (T p).re := by
    intro p hp
    have hcp : ∀ j, |c p j| ≤ (R : ℤ) := by
      intro j
      have := mem_range.mp (Fintype.mem_piFinset.mp hp j)
      simp only [c]
      rw [abs_le]
      constructor <;> omega
    have hκ' : (0 : ℝ) < κ := by exact_mod_cast hκ
    by_cases hμ : w337575 ν (c p) = 1
    · simp only [T]
      rw [hrel _ hμ, hμ]
      simp only [inv_one, mul_one, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
      have := hA p
      nlinarith [mul_nonneg (hA p) (Nat.cast_nonneg (α := ℝ) W)]
    · have hg := w328243 (c p) hcp hμ
      have w441133 : ‖w337575 ν (c p)‖ = 1 := w028474 hν _
      have hsub : 0 < ‖w337575 ν (c p) - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hμ)
      have hG : ‖∑ q ∈ range W, w337575 ν (c p) ^ (N₀ + q)‖ ≤ 2 * κ := by
        simp only [pow_add, ← mul_sum]
        rw [norm_mul, norm_pow, w441133, one_pow, one_mul, geom_sum_eq hμ, norm_div,
          div_le_iff₀ hsub]
        have h2 : ‖w337575 ν (c p) ^ W - 1‖ ≤ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_pow, w441133, one_pow, norm_one]
          norm_num
        rw [div_le_iff₀ hκ'] at hg
        nlinarith
      have hT : ‖T p‖ ≤ 2 * κ * A p := by
        simp only [T]
        rw [norm_mul, norm_mul, norm_inv, w028474 hz, inv_one, mul_one,
          Complex.norm_of_nonneg (hA p)]
        nlinarith [hA p]
      linarith [neg_abs_le (T p).re, Complex.abs_re_le_norm (T p)]
  let p₀ : Fin n → ℕ := fun _ => R
  have hp₀ : p₀ ∈ P := Fintype.mem_piFinset.mpr fun _ => mem_range.mpr (show R < 2 * R + 1 by omega)
  have hc₀ : c p₀ = 0 := by
    funext j
    simp [c, p₀]
  have hT₀ : (T p₀).re = A p₀ * W := by
    simp only [T]
    rw [hc₀]
    simp [w337575]
  have hA₀ : 1 / (2 * (R : ℝ) + 1) ^ n ≤ A p₀ := by
    have := w282101 n R
    simpa [A, p₀, div_pow] using this
  have w444747 : (∑ q ∈ range W, F (x q)).re ≤ W * (1 - 1 / (4 * (k : ℝ) ^ 2)) ^ R := by
    rw [Complex.re_sum]
    calc ∑ q ∈ range W, (F (x q)).re ≤ ∑ _q ∈ range W, (1 - 1 / (4 * (k : ℝ) ^ 2)) ^ R :=
          sum_le_sum fun q hq => w974735 q (mem_range.mp hq)
      _ = W * (1 - 1 / (4 * (k : ℝ) ^ 2)) ^ R := by rw [sum_const, card_range, nsmul_eq_mul]
  have w563538 : A p₀ * W - 2 * κ ≤ (∑ q ∈ range W, F (x q)).re := by
    rw [hS, Complex.re_sum, ← add_sum_erase P _ hp₀, hT₀]
    have h1 : ∑ p ∈ P.erase p₀, -(2 * κ * A p) ≤ ∑ p ∈ P.erase p₀, (T p).re :=
      sum_le_sum fun p hp => w220495 p (mem_of_mem_erase hp)
    have h2 : ∑ p ∈ P.erase p₀, A p ≤ 1 :=
      w959942 ▸ sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun p _ _ => hA p
    rw [sum_neg_distrib, ← mul_sum] at h1
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * κ)
    linarith
  have hD : (0 : ℝ) < 1 / (2 * (R : ℝ) + 1) ^ n := by positivity
  have h1 : (W : ℝ) * (1 - 1 / (4 * (k : ℝ) ^ 2)) ^ R ≤ W * (1 / (2 * (2 * (R : ℝ) + 1) ^ n)) :=
    mul_le_mul_of_nonneg_left w421684 (Nat.cast_nonneg _)
  have h2 : (W : ℝ) * (1 / (2 * (R : ℝ) + 1) ^ n) ≤ W * A p₀ :=
    mul_le_mul_of_nonneg_left hA₀ (Nat.cast_nonneg _)
  have h3 : (W : ℝ) * (1 / (2 * (2 * (R : ℝ) + 1) ^ n)) =
      (W * (1 / (2 * (R : ℝ) + 1) ^ n)) / 2 := by ring
  have h4 : (W : ℝ) * (1 / (2 * (R : ℝ) + 1) ^ n) = 4 * κ + 1 / (2 * (R : ℝ) + 1) ^ n := by
    rw [w292249]
    field_simp
  linarith

end w439130.v447140.v804606
