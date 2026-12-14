import Mathlib
import P.M75267
import P.M68118

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w997988

open Complex Set Filter Topology Metric

noncomputable def v202846 (n : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))

noncomputable def w653228 (r : ℝ) (n j : ℕ) : ℂ :=
  (r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (n : ℂ))

noncomputable def w293423 (r : ℝ) (n j : ℕ) (s : ℂ) : ℂ :=
  (1 / (n : ℂ)) * ∑ m ∈ Finset.range n, (s / w653228 r n j) ^ m

noncomputable def w793675 (φ : ℂ → ℂ) (r : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.range n, φ (w653228 r n j) * w293423 r n j s

theorem w444871 (r : ℝ) (n j : ℕ) : w653228 r n j = (r : ℂ) * v202846 n ^ j := by
  rw [w653228, v202846, ← Complex.exp_nat_mul]; congr 2; ring

theorem w240503 {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (v202846 n) n :=
  Complex.isPrimitiveRoot_exp n hn.ne'

theorem w288521 {n : ℕ} (hn : 0 < n) (j : ℕ) : ‖v202846 n ^ j‖ = 1 := by
  rw [norm_pow, (w240503 hn).norm'_eq_one hn.ne', one_pow]

theorem w105142 {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) (j : ℕ) : ‖w653228 r n j‖ = r := by
  rw [w444871, norm_mul, w288521 hn, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr]

theorem w554145 {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) {j k : ℕ} (hj : j < n) (hk : k < n) :
    w293423 r n j (w653228 r n k) = if j = k then 1 else 0 := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hω := w240503 hn
  have w038838 : v202846 n ≠ 0 := hω.ne_zero hn.ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [w293423, w444871, w444871]
  have hq : (r : ℂ) * v202846 n ^ k / ((r : ℂ) * v202846 n ^ j) = v202846 n ^ k / v202846 n ^ j := by
    field_simp
  rw [hq]
  split_ifs with hjk
  · subst hjk
    have : v202846 n ^ j / v202846 n ^ j = 1 := div_self (pow_ne_zero _ w038838)
    rw [this]; simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    field_simp
  · have w713276 : v202846 n ^ k / v202846 n ^ j ≠ 1 := by
      intro h
      rw [div_eq_one_iff_eq (pow_ne_zero _ w038838)] at h
      exact hjk (hω.pow_inj hk hj h).symm
    rw [geom_sum_eq w713276]
    have w462571 : (v202846 n ^ k / v202846 n ^ j) ^ n = 1 := by
      rw [div_pow, ← pow_mul, ← pow_mul, mul_comm k, mul_comm j, pow_mul, pow_mul, hω.pow_eq_one,
        one_pow, one_pow, div_one]
    rw [w462571]; simp

theorem w363928 (φ : ℂ → ℂ) {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k < n) :
    w793675 φ r n (w653228 r n k) = φ (w653228 r n k) := by
  rw [w793675, Finset.sum_eq_single k]
  · rw [w554145 hr hn hk hk, if_pos rfl, mul_one]
  · intro j hj hjk
    rw [w554145 hr hn (Finset.mem_range.1 hj) hk, if_neg hjk, mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 hk) h

theorem w120719 {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) (j : ℕ) {s : ℂ} {B : ℝ}
    (hB : ∀ m : ℕ, m < n → (‖s‖ / r) ^ m ≤ B) : ‖w293423 r n j s‖ ≤ B := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [w293423, norm_mul]
  have h1 : ‖∑ m ∈ Finset.range n, (s / w653228 r n j) ^ m‖ ≤ n * B := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ m ∈ Finset.range n, ‖(s / w653228 r n j) ^ m‖ ≤ B := by
      intro m hm
      rw [norm_pow, norm_div, w105142 hr hn]; exact hB m (Finset.mem_range.1 hm)
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have h2 : ‖(1 : ℂ) / (n : ℂ)‖ = 1 / (n : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [h2]
  calc 1 / (n : ℝ) * ‖∑ m ∈ Finset.range n, (s / w653228 r n j) ^ m‖ ≤ 1 / (n : ℝ) * (n * B) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = B := by field_simp

theorem w119568 (φ : ℂ → ℂ) {r ε : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) {s : ℂ} {B : ℝ}
    (hB : ∀ m : ℕ, m < n → (‖s‖ / r) ^ m ≤ B)
    (w925635 : ∀ j : ℕ, j < n → ‖φ (w653228 r n j)‖ ≤ ε) : ‖w793675 φ r n s‖ ≤ n * ε * B := by
  have hB0 : 0 ≤ B := le_trans (by positivity) (hB 0 hn)
  rw [w793675]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ j ∈ Finset.range n, ‖φ (w653228 r n j) * w293423 r n j s‖ ≤ ε * B := by
    intro j hj
    rw [norm_mul]
    exact mul_le_mul (w925635 j (Finset.mem_range.1 hj)) (w120719 hr hn j hB)
      (norm_nonneg _) (le_trans (norm_nonneg _) (w925635 j (Finset.mem_range.1 hj)))
  refine (Finset.sum_le_sum this).trans ?_
  simp [mul_assoc]

end w733392.w556726.w997988

namespace w733392.w556726.w997988

open Complex Set Filter Topology Metric

theorem w234740 {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ^ n - (r : ℂ) ^ n = 0) :
    ∃ i < n, w653228 r n i = z := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have : NeZero n := ⟨hn.ne'⟩
  have h1 : (z / r) ^ n = 1 := by
    rw [div_pow, sub_eq_zero.1 hz, div_self (pow_ne_zero _ hr')]
  obtain ⟨i, hi, hω⟩ := (w240503 hn).eq_pow_of_pow_eq_one h1
  refine ⟨i, hi, ?_⟩
  rw [w444871, hω]; field_simp

theorem w794534 : w733392.w556726.A.w312113 := by
  intro φ M ε r n hn hr w367731 hε hd hM w925635 s hs
  have w387732 : ∀ j : ℕ, j < n → ‖φ (w653228 r n j)‖ ≤ ε := w925635
  have w646646 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr1 : r ≤ 1 := by linarith
  have hrn : r ^ n ≤ r := pow_le_of_le_one hr.le hr1 hn.ne'
  set P : ℂ → ℂ := w793675 φ r n with hP
  set sf : ℂ → ℂ := fun w => w ^ n - (r : ℂ) ^ n with w827350
  set g : ℂ → ℂ := fun w => φ w - P w with hg
  have w513159 : Differentiable ℂ P := by
    rw [hP]; unfold w793675 w293423; fun_prop
  have w361782 : Differentiable ℂ sf := by rw [w827350]; fun_prop
  have w005232 : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have hfr : frontier (ball (0 : ℂ) 1) = sphere 0 1 := frontier_ball 0 one_ne_zero
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    (hd.mono ball_subset_closedBall).sub w513159.differentiableOn
  have w783857 : ContinuousOn g (closure (ball (0 : ℂ) 1)) := by
    rw [w005232]; exact hd.continuousOn.sub w513159.continuous.continuousOn
  have w513578 : ∀ z, sf z = 0 → g z = 0 := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := w234740 hr hn hz
    simp only [hg, hP, w363928 φ hr hn hi, sub_self]
  have w579418 : ∀ z ∈ ball (0 : ℂ) 1, sf z = 0 → g z = 0 ∧ deriv sf z ≠ 0 := by
    intro z _ hz
    refine ⟨w513578 z hz, ?_⟩
    have w197245 : HasDerivAt sf ((n : ℂ) * z ^ (n - 1)) z := by
      rw [w827350]; exact (hasDerivAt_pow n z).sub_const _
    rw [w197245.deriv]
    have w333658 : z ≠ 0 := by
      rintro rfl
      have : (r : ℂ) ^ n = 0 := by simpa [w827350, zero_pow hn.ne'] using hz
      exact pow_ne_zero n (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0) this
    exact mul_ne_zero (by exact_mod_cast hn.ne') (pow_ne_zero _ w333658)
  have w825584 : ∀ z : ℂ, ‖z‖ = 1 → 1 / 2 ≤ ‖sf z‖ := by
    intro z hz
    have h1 : ‖z ^ n‖ - ‖(r : ℂ) ^ n‖ ≤ ‖sf z‖ := norm_sub_norm_le _ _
    rw [norm_pow, hz, one_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at h1
    linarith
  have hout : ∀ z ∈ closure (ball (0 : ℂ) 1), z ∉ ball (0 : ℂ) 1 → sf z ≠ 0 := by
    intro z hz hz'
    rw [w005232, mem_closedBall, dist_zero_right] at hz
    rw [mem_ball, dist_zero_right, not_lt] at hz'
    have := w825584 z (le_antisymm hz hz')
    intro h0; rw [h0, norm_zero] at this; linarith
  have w134881 := w063640 isOpen_ball hgd w361782 w783857 w579418 hout
  set C : ℝ := 2 * (M + n * ε * (1 / r) ^ (n - 1)) with hC
  have w877640 : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ m : ℕ, m < n → (‖z‖ / r) ^ m ≤ (1 / r) ^ (n - 1) := by
    intro z hz m hm
    have h1r : 1 ≤ 1 / r := by rw [le_div_iff₀ hr]; linarith
    calc (‖z‖ / r) ^ m ≤ (1 / r) ^ m :=
          pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hz hr.le) m
      _ ≤ (1 / r) ^ (n - 1) := pow_le_pow_right₀ h1r (by omega)
  have w700477 : ∀ z ∈ frontier (ball (0 : ℂ) 1), ‖w972899 g sf z‖ ≤ C := by
    intro z hz
    rw [hfr, mem_sphere, dist_zero_right] at hz
    have hs0 : sf z ≠ 0 := by
      have := w825584 z hz; intro h0; rw [h0, norm_zero] at this; linarith
    rw [w759559 hs0, norm_div]
    have w101753 : ‖g z‖ ≤ M + n * ε * (1 / r) ^ (n - 1) := by
      have h1 : ‖g z‖ ≤ ‖φ z‖ + ‖P z‖ := norm_sub_le _ _
      have h2 := hM z hz.le
      have h3 : ‖P z‖ ≤ n * ε * (1 / r) ^ (n - 1) :=
        w119568 φ hr hn (w877640 z hz.le) w387732
      linarith
    have w240261 := w825584 z hz
    rw [div_le_iff₀ (by linarith), hC]
    nlinarith [norm_nonneg (g z)]
  have w841675 : s ∈ closure (ball (0 : ℂ) 1) := by
    rw [w005232, mem_closedBall, dist_zero_right]; linarith
  have hq := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball w134881 w700477 w841675
  have w430188 : φ s = P s + sf s * w972899 g sf s := by
    rw [w567395 (w513578 s)]; simp [hg]
  have hPs : ‖P s‖ ≤ n * ε * 1 := by
    refine w119568 φ hr hn (fun m _ => ?_) w387732
    exact pow_le_one₀ (by positivity) (by rw [div_le_one hr]; exact hs)
  have w904089 : ‖sf s‖ ≤ 2 * r ^ n := by
    have h1 : ‖sf s‖ ≤ ‖s ^ n‖ + ‖(r : ℂ) ^ n‖ := norm_sub_le _ _
    rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at h1
    have : ‖s‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg _) hs n
    linarith
  have w036682 : r ^ n * (1 / r) ^ (n - 1) = r := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, mul_comm (r ^ k) r, mul_assoc, ← mul_pow,
      mul_one_div_cancel hr.ne', one_pow, mul_one]
  have w728137 : ‖sf s * w972899 g sf s‖ ≤ 2 * r ^ n * C := by
    rw [norm_mul]; exact mul_le_mul w904089 hq (norm_nonneg _) (by positivity)
  have w354342 : 2 * r ^ n * C = 4 * M * r ^ n + 4 * n * ε * r := by
    have : 2 * r ^ n * C = 4 * M * r ^ n + 4 * n * ε * (r ^ n * (1 / r) ^ (n - 1)) := by
      rw [hC]; ring
    rw [this, w036682]
  rw [w430188]
  have hfin : (n : ℝ) * ε + (4 * M * r ^ n + 4 * n * ε * r) ≤ 5 * n * ε + 4 * M * r ^ n := by
    have : 4 * (n : ℝ) * ε * r ≤ 4 * n * ε := by
      have h0 : 0 ≤ 4 * (n : ℝ) * ε := by positivity
      nlinarith
    linarith
  calc ‖P s + sf s * w972899 g sf s‖ ≤ ‖P s‖ + ‖sf s * w972899 g sf s‖ := norm_add_le _ _
    _ ≤ n * ε * 1 + 2 * r ^ n * C := add_le_add hPs w728137
    _ ≤ 5 * n * ε + 4 * M * r ^ n := by rw [w354342, mul_one]; exact hfin

end w733392.w556726.w997988

namespace w733392.w556726

theorem w310436 : w733392.w556726.A.w312113 := w733392.w556726.w997988.w794534

end w733392.w556726
