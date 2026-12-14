import P.M20073
import P.M36788
import P.M44023
import P.M81101

open scoped NNReal
noncomputable section
namespace w403962.w816080
open w357961 w357961.w075803 w903466

private theorem w765793 {J t k x : ℝ} (w513829 : 1 ≤ J) (ht : 3 ≤ t) (hk : k ≤ t)
    (w354342 : Real.exp (-t) ≤ J⁻¹) (hx : x ≤ -t ^ 2) : k * Real.exp x ≤ J ^ (-1 / 2 : ℝ) := by
  have e0 := (Real.exp_pos (-t)).le
  have h1 : Real.exp x ≤ Real.exp (-t) * Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h2 : t * Real.exp (-t) ≤ 1 := by
    calc t * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp t]) e0
      _ = 1 := by rw [← Real.exp_add]; simp
  have hi : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ w513829
  have w802658 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have h3 : J⁻¹ ≤ J ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le w513829 (by norm_num)
  calc k * Real.exp x ≤ t * (Real.exp (-t) * Real.exp (-t) * Real.exp (-t)) :=
        mul_le_mul hk h1 (Real.exp_pos x).le (by linarith)
    _ = (t * Real.exp (-t)) * (Real.exp (-t) * Real.exp (-t)) := by ring
    _ ≤ 1 * (J⁻¹ * J⁻¹) := mul_le_mul h2 (mul_le_mul w354342 w354342 e0 w802658) (by positivity) zero_le_one
    _ ≤ J⁻¹ := by nlinarith
    _ ≤ _ := h3

private theorem w793450 {J : ℝ} (w513829 : 9 ≤ J) (s : ℕ) (hs : (s : ℝ) ≤ Real.exp (3 * J)) :
    ht (-(s : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := by
  have e : ht (-(s : ℤ), 1) = Real.log ((max s 1 : ℕ) : ℝ) := by simp [ht]
  have h3 : Real.log ((max s 1 : ℕ) : ℝ) ≤ 3 * J := by
    have hm : (1 : ℝ) ≤ ((max s 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right s 1
    rw [Real.log_le_iff_le_exp (by linarith), Nat.cast_max, Nat.cast_one]
    exact max_le hs (Real.one_le_exp (by linarith))
  have h32 : J ^ (3 / 2 : ℝ) = J * √J := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hsq : (3 : ℝ) ≤ √J := Real.le_sqrt_of_sq_le (by linarith)
  rw [e, h32]
  nlinarith

private theorem w787509 {J t : ℝ} {k X : ℕ} (ht : 186 ≤ t) (w578897 : 1 ≤ k) (hk : (k : ℝ) ≤ t)
    (hX : (X : ℝ) ≤ J ^ (1 / 10 : ℝ)) (w687945 : t ^ 30 ≤ J ^ (1 / 10 : ℝ))
    (w354342 : Real.exp (-t) ≤ J⁻¹) (w513829 : 1 ≤ J) : 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ J := by
  have w632629 : 0 < J := by linarith
  set w := J ^ (1 / 10 : ℝ) with hw
  have w607588 : J = w ^ 10 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul w632629.le]
    norm_num
  have w038255 : 1 ≤ t := by linarith
  have w342257 : t ^ 2 ≤ w := (pow_le_pow_right₀ w038255 (by norm_num)).trans w687945
  have hw1 : 1 ≤ w := (one_le_pow₀ w038255).trans w342257
  have w946225 : Real.log J ≤ t := by
    rw [Real.log_le_iff_le_exp w632629]
    rw [Real.exp_neg] at w354342
    exact (inv_le_inv₀ (Real.exp_pos t) w632629).1 w354342
  rcases Nat.eq_zero_or_pos X with rfl | w437185
  · simpa using w632629.le
  have w215903 : (1 : ℝ) ≤ k := by exact_mod_cast w578897
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast w437185
  have w379370 : 2 * (k : ℝ) * X ≤ w ^ 10 := by
    have a2 : 2 * (k : ℝ) * X ≤ t * t * w := mul_le_mul (by nlinarith) hX (by positivity)
      (by positivity)
    have w560602 : w ^ 2 ≤ w ^ 10 := pow_le_pow_right₀ hw1 (by norm_num)
    nlinarith
  have w463900 : Real.log (2 * k * X) ≤ t :=
    (Real.log_le_log (by positivity) (w607588 ▸ w379370)).trans w946225
  have w823810 : 0 ≤ Real.log (2 * k * X) := Real.log_nonneg (by nlinarith)
  have w477819 : (X : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hX 2
  have w466624 : w ^ 3 ≤ w ^ 10 := pow_le_pow_right₀ hw1 (by norm_num)
  calc 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ t * w ^ 2 * t :=
        mul_le_mul (mul_le_mul ht w477819 (by positivity) (by linarith)) w463900 w823810 (by positivity)
    _ = t ^ 2 * w ^ 2 := by ring
    _ ≤ w * w ^ 2 := mul_le_mul_of_nonneg_right w342257 (sq_nonneg w)
    _ = w ^ 3 := by ring
    _ ≤ J := w607588 ▸ w466624

namespace w444176
variable {A : v746865} {d : v622112 A} {n : ℕ} {K : w444176 d n}

private theorem w560985 (h : K.w919035) (w605702 : (K.Q : ℝ) ^ 61 ≤ K.w014017)
    (hk : (K.k : ℝ) = (K.Q : ℝ) ^ 122) :
    K.w717789 60 + 1 + K.level.lam * √(n / K.k) ≤ 2 * K.w717789 60 := by
  have w316004 : 1 ≤ K.w717789 61 := (one_le_div (h.w108856 61)).2 w605702
  have m := h.w057182 (i := 60) (j := 61) (by norm_num)
  have hQ := h.w108856 120
  have w264636 : (0 : ℝ) < 1 / (10 * (K.Q : ℝ) ^ 60) :=
    div_pos one_pos (mul_pos (by norm_num) (h.w108856 60))
  have hq : (n : ℝ) / K.k ≤ (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 := by
    rw [show (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 = 1 / (100 * (K.Q : ℝ) ^ 120) by ring, hk,
      div_le_div_iff₀ (h.w108856 122) (mul_pos (by norm_num) hQ)]
    calc (n : ℝ) * (100 * (K.Q : ℝ) ^ 120) ≤ K.Q * (K.Q * (K.Q : ℝ) ^ 120) :=
          mul_le_mul h.w553468 (mul_le_mul_of_nonneg_right h.w768790 hQ.le)
            (mul_pos (by norm_num) hQ).le h.w955518.le
      _ = 1 * (K.Q : ℝ) ^ 122 := by ring
  have hs : √((n : ℝ) / K.k) ≤ 1 / (10 * (K.Q : ℝ) ^ 60) :=
    (Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_sq w264636.le)
  have hl : K.level.lam * √((n : ℝ) / K.k) ≤ K.w717789 60 / 10 := by
    calc K.level.lam * √((n : ℝ) / K.k) ≤ K.level.lam * (1 / (10 * (K.Q : ℝ) ^ 60)) :=
          mul_le_mul_of_nonneg_left hs h.w355061.le
      _ = K.w717789 60 / 10 := by simp only [w717789]; ring
  linarith

end w444176

namespace w062365
variable {A : v746865} {d : v622112 A} {n : ℕ} {S : w361980 d n} {b C : ℕ} {J t : ℝ} {Q : ℕ}

theorem w824416 (h : w062365 S b C J t Q) :
    (w942212 S b J t Q).w291762 := by
  obtain ⟨-, -, w273730, w479898, w674138, -⟩ := w466854.w855664
  obtain ⟨-, -, -, -, -, -, -, -, -, -, w546358, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w946861,
    -⟩ := w982958.w485728
  have hN := h.w322204
  obtain ⟨w747676, w061305, -, htJ, w354342⟩ := h.w483221
  set K := w942212 S b J t Q
  have w146387 : (1 : ℝ) ≤ Q := by exact_mod_cast (le_trans (by norm_num) h.w118401 : 1 ≤ Q)
  have w717004 : ∀ i, i ≤ 200 → (Q : ℝ) ^ i ≤ t := fun i hi =>
    (pow_le_pow_right₀ w146387 hi).trans h.w115822
  have w038255 : (1 : ℝ) ≤ t := by linarith
  have w942730 : (K.k : ℝ) = (Q : ℝ) ^ 122 := by simp [K, w942212]
  have w666504 : (K.k : ℝ) ≤ t := w942730 ▸ w717004 122 (by norm_num)
  have w053627 : 2 ≤ K.k := hN.nodes.1
  have w306636 : 0 < K.k := by omega
  have hJ1 : (1 : ℝ) ≤ J := hN.w388164
  have w798810 : (9 : ℝ) ≤ J := by
    have := hN.w144903
    have := pow_le_pow_right₀ w146387 (by norm_num : 1 ≤ 60)
    have : (100 : ℝ) ≤ Q := by exact_mod_cast h.w118401
    simp only [K, w942212] at *
    linarith
  have w262862 : (K.Q : ℝ) ^ 61 ≤ K.w014017 :=
    (w717004 61 (by norm_num)).trans ((le_self_pow₀ w038255 (by norm_num)).trans w061305)
  intro σ _ _ Z z α γ a y w660186
  have hfin : A.w152852 y := w660186.rep.1.1
  obtain ⟨F⟩ := w273730 Z z α γ y K.ρ₀ K.k K.k (fun v : Fin K.k => ((v : ℕ) : ℤ) + 1) 0 w660186.w024166
    w660186.ne (fun v w e => Fin.ext (by simpa using e))
    (fun v => by have := v.isLt; rw [abs_of_nonneg (by positivity)]; omega)
    w306636 hfin w660186.w456294.1
  have w112801 : ∀ s : ℕ, F.v732368 (-(s : ℤ), 1) := fun s =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by dsimp only; omega⟩
  refine ⟨fun s => F.v368323 (-(s : ℤ), 1), fun s hs => ?_, fun s u G L a₀ hs hu hL => ?_⟩
  · have w328243 : z γ + t ^ 2 ≤ z α := w660186.w938749
    have hπ : (K.k : ℝ) * Real.exp (z γ - z α) ≤ K.π :=
      w765793 hJ1 (by linarith) w666504 w354342 (by linarith)
    have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
      w660186.sum_le.trans ((w717004 28 (by norm_num)).trans (le_self_pow₀ w038255 (by norm_num)))
    have hρ : (K.ρ₀ : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
    have w077346 : (K.k : ℝ) ≤ t ^ 9 := w666504.trans (le_self_pow₀ w038255 (by norm_num))
    have w409520 : (K.k : ℝ) ≤ t ^ 10 := w666504.trans (le_self_pow₀ w038255 (by norm_num))
    obtain ⟨-, hD, -, hrep⟩ := w466854.w336556 F S b C J t a _ _ _ (-(s : ℤ), 1) h.num h.w641148
        h.w054410
      w660186.ne w660186.w024166.1 hfin w660186.rep.2 hsum w660186.w903596
      ⟨w306636, w077346⟩ w409520 hρ w660186.w456294.2 (w112801 s) (w793450 w798810 s hs)
    have fib := w674138 F S (-(s : ℤ), 1) hfin (w112801 s)
    have w534835 := w946861 S _ _ _ _ _ _ (K.k : ℝ≥0) hrep
    rw [smul_inv_smul₀ (by exact_mod_cast w306636.ne' : (K.k : ℝ≥0) ≠ 0)] at w534835
    refine ⟨⟨fib.1, fib.2.1.mono (by have := hN.nodes.2.1; omega), hD.trans ?_⟩, ?_⟩
    · change J ^ 2 ≤ ((2 : ℕ) : ℝ) * J ^ 2
      push_cast
      nlinarith [sq_nonneg J]
    · refine w546358 S _ _ _ _ _ _ _ _ _ w534835 ?_ ?_ ?_
      · rw [NNReal.coe_natCast]
        exact mul_le_mul_of_nonneg_left
          (w444176.w560985 hN w262862 w942730) (Nat.cast_nonneg _)
      · push_cast
        linarith
      · change ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        push_cast
        linarith [pow_le_pow_right₀ hJ1 (by norm_num : 5 ≤ 6)]
  · have w012489 : F.w220366.w932892 (0, 1) := by simpa [v385319] using w479898 F (0, 1) (by simpa using w112801 0)
    have w041592 : F.w220366.w932892 (((-(s : ℤ) : ℤ) : ℚ), 1) := by simpa [v385319] using w479898 F _ (w112801 s)
    obtain ⟨c, hc1, w009678, hc3⟩ := w620020.w805959.w382108 A d K.k F.w220366 (-(s : ℤ)) u G
        L a₀ w053627 (by omega)
      (dvd_neg.2 (Int.natCast_dvd_natCast.2        hu)) w012489 w041592 hL
    refine ⟨c, hc1, w009678, ?_⟩
    have e0 : F.v368323 (-((0 : ℕ) : ℤ), 1)        = F.w220366.v892529 (0, 1) :=
        by simp [w466854.w954849.v368323,          v385319]
    have w410163 : F.v368323 (-(s : ℤ), 1) = F.w220366.v892529 (((-(s : ℤ) : ℤ) : ℚ), 1) := by
      simp only [w466854.w954849.v368323,          v385319, Int.cast_one]
    dsimp only
    rw [e0, w410163]
    refine hc3.trans ?_
    have hz : ∀ v, d.D (F.w220366.z v) = d.D y := fun v => by
      rw [F.w529160 v]
      exact d.w316874 (F.translation v) hfin
    have w181890 : F.w220366.w492462 = K.k * K.ρ₀ := by
      simp only [w904492.v999155.w492462, F.w282092, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    have hX : ((K.k * K.ρ₀ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) :=
      (Nat.cast_le.2 hN.nodes.2.1).trans (Nat.floor_le (Real.rpow_nonneg (by linarith) _))
    have w687945 : t ^ 30 ≤ J ^ (1 / 10 : ℝ) := (pow_le_pow_right₀ w038255 (by omega)).trans htJ
    have htail := w787509 (by linarith) w306636 w666504 hX w687945 w354342 hJ1
    have w439717 : K.J = J := rfl
    unfold w620020.w453009
    simp only [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w181890,
      F.w634693, w439717]
    linarith

end w062365

end w403962.w816080
