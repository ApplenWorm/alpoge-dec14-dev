module
public import P.M84902
public import P.M53852
public import P.M14001
import all P.M14001
import all P.M48041

@[expose] public section

namespace w461327.E
open w387988 hiding w708722 w778826 w205162 w603106 w687274 w693188 w070543 w177813 w025190
  w520912 w189312 w274780 w378477 w806003 w793129 w335448 w121813 w699184
open UpperHalfPlane Matrix Real Function.Periodic Filter Topology Asymptotics
open scoped MatrixGroups Manifold ModularForm

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : w708722 p} {F : v167553 p → w892617 p → ℍ → ℂ} {ψ : v167553 p}
  {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → w012249 p}
  {m : v167553 p → Fin r → Fin r → w012249 p} {R : v167553 p → ℍ → ℍ → ℂ}

open Finset
open scoped Classical

noncomputable def v236714 (τ w : ℍ) (x : ℕ × ℕ × ℕ) : ℝ := log⁺ ‖w949631 τ - w949631 (ofComplex ((x.1 * (w : ℂ) + x.2.1) / x.2.2))‖
def w135607 (w : ℍ) : Prop := w ∈ ModularGroup.fd ∧ w.im ≤ 2
variable {τ w : ℍ}

theorem w383479 (hτ : w135607 τ) (h : w135607 w) {k : ℕ} (w578897 : 1 ≤ k) :
    ∑ x ∈ w927908 k, v236714 τ w x ≤ 10 ^ 5 * (ArithmeticFunction.sigma 1 k * log (2 * k)) := by
  obtain ⟨hw, w503105⟩ := h
  have w513829 := w793698.1; have hS := w793698.2.2.1; have hH := w408443
  have w167635 := hH k w578897 w hw w503105 (fun x => ofComplex ((x.1 * (w : ℂ) + x.2.1) / x.2.2)) (by
    intro x hx
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hx
    have ha : 0 < x.1 := Nat.pos_of_ne_zero fun h => by rw [h] at h1; omega
    have hd : 0 < x.2.2 := by omega
    have w588651 : 0 < ((x.1 * (w : ℂ) + x.2.1) / x.2.2).im := by
      have := w.im_pos
      simp only [Complex.div_natCast_im, Complex.add_im, Complex.mul_im, Complex.natCast_re,
        coe_im, Complex.natCast_im, zero_mul, add_zero]
      positivity
    rw [ofComplex_apply_of_im_pos w588651])
  have hx : ∀ x ∈ w927908 k,
      log⁺ ‖w949631 τ - w949631 (ofComplex ((x.1 * (w : ℂ) + x.2.1) / x.2.2))‖ ≤
        (log⁺ ‖w949631 τ‖ + 101) + 7 * w884590 (ofComplex ((x.1 * (w : ℂ) + x.2.1) / x.2.2)) := by
    intro x _
    have h1 := Real.posLog_norm_add_le (w949631 τ)
      (-w949631 (ofComplex ((x.1 * (w : ℂ) + x.2.1) / x.2.2)))
    rw [norm_neg, ← sub_eq_add_neg] at h1
    linarith [w936990 w513829 hS (ofComplex ((x.1 * (w : ℂ) + x.2.1) / x.2.2)),
      Real.log_two_lt_d9]
  have hsum := Finset.sum_le_sum hx
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have c1 : (#(w927908 k) : ℝ) ≤ ArithmeticFunction.sigma 1 k := by
    refine Nat.cast_le.2 ((card_le_card_of_injOn (t := k.divisors.sigma range) (fun x => ⟨x.2.2, x.2.1⟩) (fun x a =>
      mem_sigma.2 ⟨Nat.mem_divisors.2 ⟨Dvd.intro_left _ (mem_filter.1 a).2.1, by omega⟩, mem_range.2 (mem_filter.1 a).2.2⟩)
      fun ⟨a, b, d⟩ u ⟨a', b', d'⟩ v e => ?_).trans_eq (by simp [ArithmeticFunction.sigma_one_apply]))
    cases e
    rw [show a = a' from Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt (mem_filter.1 u).2.2)
      ((mem_filter.1 u).2.1.trans (mem_filter.1 v).2.1.symm)]
  have c2 : 1 / 2 ≤ log (2 * k) := le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos
    (le_mul_of_one_le_right two_pos.le (Nat.one_le_cast.2 w578897)))
  have w915672 : log⁺ ‖w949631 τ‖ + 101 ≤ 217 := by nlinarith [(abs_le.1 (hS τ hτ.1)).2, pi_le_four, pi_pos, hτ.2]
  unfold v236714
  linarith [mul_le_mul c1 w915672 (add_nonneg posLog_nonneg (by norm_num)) (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left c2 (Nat.cast_nonneg (ArithmeticFunction.sigma 1 k)),
    (Nat.cast_nonneg (ArithmeticFunction.sigma 1 k) : (0 : ℝ) ≤ _)]

theorem w007008 {b : ℝ} (hb : 1 ≤ b) (M : ℕ) : ∑ k ∈ Icc 1 M, exp (-(k : ℝ) / b) *
    (10 ^ 5 * (ArithmeticFunction.sigma 1 k * log (2 * k))) ≤ 10 ^ 5 * (20 * b ^ 2 * log (2 * b)) := by
  have h2 := w919594 b hb (M + 1)
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.add_one_pos M), Ico_add_one_right_eq_Icc] at h2
  simp only [ArithmeticFunction.map_zero, Nat.cast_zero, zero_mul, zero_add] at h2
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h2 (by norm_num))
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem w776867 (hτ : w135607 τ) (h : w135607 w) {b : ℝ} (hb : 1 ≤ b) (M : ℕ) :
    ∑ k ∈ Icc 1 M, exp (-(k : ℝ) / b) * ∑ x ∈ w927908 k, v236714 τ w x ≤ 10 ^ 5 * (20 * b ^ 2 * log (2 * b)) :=
  (sum_le_sum fun _ a => mul_le_mul_of_nonneg_left (w383479 hτ h (mem_Icc.1 a).1) (exp_pos _).le).trans (w007008 hb M)

theorem w185195 (x) : 0 ≤ v236714 τ w x := posLog_nonneg

theorem w105560 (hτ : w135607 τ) (h : w135607 w) (hL : 1 ≤ log p) {b : ℝ} (hb : 1 ≤ b) (M : ℕ) :
    ∑ k ∈ Icc 1 M, (if p ∣ k then exp (-(k : ℝ) / (p * b)) * ∑ x ∈ w927908 k, v236714 τ w x else 0) ≤
      2 * p * (3 * log p) * (10 ^ 5 * (20 * b ^ 2 * log (2 * b))) := by
  have hp := (Fact.out : p.Prime)
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.pos
  refine (w818068 hp.pos M fun k => mul_nonneg (exp_pos _).le (sum_nonneg fun x _ => w185195 x)).trans
    (((sum_le_sum fun k a => ?_).trans_eq (mul_sum _ _ _).symm).trans (mul_le_mul_of_nonneg_left (w007008 hb M) (by positivity)))
  have w456038 := (mem_Icc.1 a).1
  have c1 : ArithmeticFunction.sigma 1 (p * k) ≤ 2 * p * ArithmeticFunction.sigma 1 k := by
    simp only [ArithmeticFunction.sigma_one_apply]
    rw [Nat.divisors_mul, mul_def]
    refine (sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans ?_
    rw [sum_product, ← sum_mul_sum, hp.sum_divisors]
    exact Nat.mul_le_mul_right _ (by have := hp.pos; omega)
  have c2 : 1 / 2 ≤ log (2 * k) := le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos
    (le_mul_of_one_le_right two_pos.le (Nat.one_le_cast.2 w456038)))
  have w915672 : log (2 * (p * k : ℕ)) ≤ 3 * log p * log (2 * k) := by
    rw [Nat.cast_mul, mul_left_comm, log_mul p0.ne' (by positivity)]; nlinarith
  rw [show -((p * k : ℕ) : ℝ) / (p * b) = -k / b by push_cast; field_simp, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((w383479 hτ h (Nat.mul_pos hp.pos w456038)).trans ((mul_le_mul_of_nonneg_left (mul_le_mul
    (Nat.cast_le.2 c1) w915672 (by exact_mod_cast log_natCast_nonneg (2 * (p * k))) (Nat.cast_nonneg _)) (by norm_num)).trans_eq
    (by push_cast; ring))) (exp_pos _).le

theorem v779542 (hτ : w135607 τ) (h : w135607 w) (M : ℕ) : ∑ k ∈ Icc 1 M, exp (-(k : ℝ) / p ^ 2) *
    ∑ x ∈ w927908 k with p ∣ x.1 ∧ p ∣ x.2.1 ∧ p ∣ x.2.2, v236714 τ w x ≤ 10 ^ 5 * 20 := by
  have hp := (Fact.out : p.Prime).pos
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  refine le_trans (sum_le_sum fun k _ => ?_) ((w818068 (pow_pos hp 2) M (g := fun k => exp (-(k : ℝ) / p ^ 2) *
    ∑ x ∈ w927908 k with p ∣ x.1 ∧ p ∣ x.2.1 ∧ p ∣ x.2.2, v236714 τ w x) fun k => mul_nonneg (exp_pos _).le
    (sum_nonneg fun x _ => w185195 x)).trans ((sum_le_sum fun k hk => ?_).trans ((w776867 hτ h le_rfl M).trans
    (by rw [mul_one (2 : ℝ)]; linarith [log_two_lt_d9]))))
  · split_ifs with e
    · rfl
    · rw [filter_false_of_mem fun x a (b : _ ∧ _ ∧ _) => e (by rw [← (mem_filter.1 a).2.1, sq]; exact mul_dvd_mul b.1 b.2.2),
        sum_empty, mul_zero]
  · rw [show -((p ^ 2 * k : ℕ) : ℝ) / p ^ 2 = -k / 1 by push_cast; field_simp]
    refine mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (t := (w927908 k).image fun x =>
      (p * x.1, p * x.2.1, p * x.2.2)) ?_ fun x _ _ => w185195 x).trans ((sum_image_le_of_nonneg fun x _ => w185195 x).trans_eq
      (sum_congr rfl fun x _ => ?_))) (exp_pos _).le
    · rintro ⟨a, b, d⟩ u
      simp only [w927908, mem_filter] at u
      obtain ⟨⟨-, u, v⟩, ⟨a, rfl⟩, ⟨b, rfl⟩, d, rfl⟩ := u
      obtain rfl : a * d = k := Nat.eq_of_mul_eq_mul_left (pow_pos hp 2) (by rw [← u]; ring)
      have := Nat.lt_of_mul_lt_mul_left v
      have := Nat.le_mul_of_pos_right a (Nat.zero_lt_of_lt this)
      have := Nat.le_mul_of_pos_left d (Nat.pos_of_mul_pos_right (mem_Icc.1 hk).1)
      exact mem_image.2 ⟨(a, b, d), by simp [w927908]; omega, rfl⟩
    · simp only [v236714, Nat.cast_mul, mul_assoc, ← mul_add, mul_div_mul_left _ _ p0]

theorem v418865 (hp : 37 ≤ p) (f : SL(2, ZMod p) → ℍ → ℂ) (a : ℕ) (h1 : ∀ g, MDiff (fun z => f g z * ModularForm.discriminant z ^ a) ∧
      IsBoundedAtImInfty fun z => f g z * ModularForm.discriminant z ^ a)
    (h2 : ∀ g (γ : SL(2, ℤ)) z, f g (γ • z) = f (g * SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) z) : ∃ w, w135607 w ∧ ∀ z,
      Fintype.card SL(2, ZMod p) * log⁺ ‖f 1 z‖ ≤
        log⁺ ‖∏ g, f g w‖ + Fintype.card SL(2, ZMod p) * (a * (10 ^ 16 * (log⁺ ‖w949631 z‖ + log p ^ 3))) := by
  have hp' : (37 : ℝ) ≤ p := by exact_mod_cast hp
  have hL : 1 ≤ log (p : ℝ) ^ 3 := one_le_pow₀ (by rw [le_log_iff_exp_le (by linarith)]; linarith [exp_one_lt_d9])
  have hnorm : ∀ g (z : ℍ), w387988.w556623 (6 * a : ℕ) (fun z => f g z * ModularForm.discriminant z ^ a) z =
      ‖f g z‖ * (‖ModularForm.discriminant z‖ * z.im ^ 6) ^ a := fun φ z => by
    rw [w387988.w556623, rpow_natCast, norm_mul, norm_pow, mul_pow, pow_mul, mul_assoc]
  obtain ⟨w, hw, hb⟩ := w545620 _ _ _ (6 * a : ℕ) ((p : ℝ) ^ 160) _ (fun g => (h1 g).1) (fun g => (h1 g).2)
    (Nat.cast_nonneg _) (one_le_pow₀ (by linarith)) (Nat.ceil_pos.2 (by
      have := log_pos (one_lt_pow₀ (show (1 : ℝ) < p by linarith) (n := 160) (by norm_num))
      positivity)) (fun g γ z => by rw [hnorm, hnorm, w433897, h2]) (w649101 w956558 hp)
  obtain ⟨hw0, hw1, w503105⟩ := w644424 hw
  refine ⟨w, ⟨hw0, w503105⟩, fun z => ?_⟩
  obtain ⟨γ, hτ⟩ := ModularGroup.exists_smul_mem_fd z
  rw [← inv_mul_cancel (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ), ← h2, ← w340991 γ z]
  generalize γ • z = τ₂ at hτ
  generalize (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)⁻¹ = g
  have h1 := hb g τ₂
  have h3 := w559025 hp (Nat.cast_nonneg (6 * a))
  simp only [hnorm] at h1
  rw [prod_mul_distrib, prod_const, card_univ, ← norm_prod] at h1
  have w328581 : 0 ≤ log⁺ ‖w949631 τ₂‖ := posLog_nonneg
  rcases le_total ‖f g τ₂‖ 1 with h0 | h0
  · rw [(posLog_eq_zero_iff _).2 (by rwa [abs_norm]), mul_zero]
    exact add_nonneg posLog_nonneg (by positivity)
  rw [posLog_eq_log (by rwa [abs_norm])]
  generalize w387988.w494153 _ _ _ _ = E at h1 h3
  generalize Fintype.card SL(2, ZMod p) = G at h1
  have hy : 1 / 2 ≤ τ₂.im := by
    nlinarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ, τ₂.im_pos]
  have w974735 : ‖ModularForm.discriminant w‖ * w.im ^ 6 ≤ exp 255 := by
    have h2 : exp (-2 * π * w.im) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
    calc _ ≤ (4 * 1 * 2 ^ 6 : ℝ) := by
          gcongr
          exact (w496973 w (by linarith)).trans (by gcongr)
      _ ≤ exp 255 := by linarith [Real.add_one_le_exp 255]
  have w800715 : exp (-2 * π * τ₂.im - 3 + 6 * log τ₂.im) ≤
      ‖ModularForm.discriminant τ₂‖ * τ₂.im ^ 6 := by
    rw [Real.exp_add, show 6 * log τ₂.im = log (τ₂.im ^ 6) by rw [Real.log_pow]; norm_num,
      Real.exp_log (pow_pos τ₂.im_pos 6), Real.exp_sub]
    gcongr
    refine le_trans ?_ (w552559 τ₂ hy)
    gcongr
    linarith [Real.add_one_le_exp 3]
  have h4 : |log τ₂.im| ≤ log τ₂.im + 2 := by
    have h5 := Real.log_le_log (by norm_num) hy
    rw [one_div, Real.log_inv] at h5
    exact abs_le.2 ⟨by linarith [Real.log_two_lt_d9], by linarith⟩
  have h5 := (abs_le.1 (w793698.2.2.1 τ₂ hτ)).1
  have w911673 : (exp (log ‖f g τ₂‖) * exp (-2 * π * τ₂.im - 3 + 6 * log τ₂.im) ^ a) ^ G ≤
      exp (log⁺ ‖∏ g, f g w‖) * (exp 255 ^ a) ^ G * exp (G * ((6 * a : ℕ) * |log τ₂.im| + E)) := by
    rw [exp_log (one_pos.trans_le h0)]
    refine le_trans (by gcongr) (h1.trans ?_)
    gcongr
    exact (le_exp_log _).trans (exp_le_exp.2 (le_max_right _ _))
  simp only [← exp_nat_mul, ← exp_add, exp_le_exp] at w911673
  push_cast at h3 w911673
  have q : (0 : ℝ) ≤ G * a := by positivity
  linarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg G), mul_le_mul_of_nonneg_left h4 q, mul_le_mul_of_nonneg_left h5 q,
    mul_le_mul_of_nonneg_left hL q, mul_nonneg q w328581]

end w461327.E
