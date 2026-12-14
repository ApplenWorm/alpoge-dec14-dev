import P.M20073
import P.M78848
import P.M36788
import P.M81101

open scoped NNReal
noncomputable section
namespace w403962.w816080
open w357961 w357961.w075803 w903466

private theorem w579615 {t lam P R : ℝ} {b : ℕ} (hb : 20 ≤ b) (hP : 1 ≤ P)
    (ht : 8 * P ≤ t) (w605702 : t ^ b ≤ lam) (hR : R ≤ t ^ (b + 16)) :
    2 + √(12 * R + 8) ≤ lam / P := by
  have w038255 : 1 ≤ t := by linarith
  have hP0 : 0 < P := by linarith
  have w802162 : 0 ≤ t ^ b := by positivity
  have w306891 : 1 ≤ t ^ (b + 16) := one_le_pow₀ w038255
  have hsq : t ^ (b + 16) * t ^ 4 ≤ t ^ b * t ^ b := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ w038255 (by omega)
  have h2 : (8 * P) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht 2
  have h4 : 80 * P ^ 2 ≤ t ^ 4 := by
    nlinarith [mul_le_mul h2 h2 (by positivity) (by positivity),
      mul_le_mul_of_nonneg_left (one_le_pow₀ hP : 1 ≤ P ^ 2) (sq_nonneg P)]
  have w619423 : (12 * R + 8) * (2 * P) ^ 2 ≤ lam ^ 2 := by
    have h5 : t ^ b * t ^ b ≤ lam * lam := mul_le_mul w605702 w605702 w802162 (w802162.trans w605702)
    nlinarith [mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ t ^ (b + 16))]
  have hs : √(12 * R + 8) ≤ lam / (2 * P) :=
    Real.sqrt_le_iff.2 ⟨by have := w802162.trans w605702; positivity,
      by rw [div_pow, le_div_iff₀ (by positivity)]; exact w619423⟩
  have hl : 2 ≤ lam / (2 * P) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [le_self_pow₀ w038255 (by omega : b ≠ 0)]
  have e : lam / P = lam / (2 * P) + lam / (2 * P) := by field_simp; ring
  linarith

private theorem w674176 {lam P n k : ℝ} (hP : 0 < P) (hk : 0 < k)
    (hnk : n * (4 * P ^ 2) ≤ k) (w605702 : 2 * P ≤ lam) : 1 + lam * √(n / k) ≤ lam / P := by
  have hs : √(n / k) ≤ 1 / (2 * P) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, div_le_div_iff₀ hk (by positivity)]
    nlinarith
  have h1 : lam * √(n / k) ≤ lam / (2 * P) :=
    (mul_le_mul_of_nonneg_left hs (by linarith)).trans_eq (mul_one_div _ _)
  have h2 : 1 ≤ lam / (2 * P) := by rw [le_div_iff₀ (by positivity)]; linarith
  have e : lam / P = lam / (2 * P) + lam / (2 * P) := by field_simp; ring
  linarith

private theorem w414485 {m X k R τ e : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hX : X / k ≤ R)
    (hR : 0 ≤ R) (hτ : τ ≤ 1) (he : 2 + √(12 * R + 8) ≤ e) :
    2 * m + √(m ^ 2 * (8 * (X / k) + 4) + 4 * m * (R + 1) * τ / k) ≤ m * e := by
  have hm0 : 0 ≤ m := by linarith
  have h1 : 4 * m * (R + 1) * τ / k ≤ 4 * m ^ 2 * (R + 1) := by
    rw [div_le_iff₀ (by linarith)]
    have a : 0 ≤ 4 * m * (R + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hτ a, mul_le_mul_of_nonneg_left hm a,
      mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ 4 * m ^ 2 * (R + 1))]
  have h2 : m ^ 2 * (8 * (X / k) + 4) ≤ m ^ 2 * (8 * R + 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg m)
  have hsq : √(m ^ 2 * (8 * (X / k) + 4) + 4 * m * (R + 1) * τ / k) ≤ m * √(12 * R + 8) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith⟩
  nlinarith

private theorem w734379 {t J H x : ℝ} (ht : 4000 ≤ t) (w513829 : 1 ≤ J)
    (w354342 : Real.exp (-t) ≤ J⁻¹) (hH : H ≤ t) (hx : x ≤ -t ^ 2) :
    H * Real.exp x ≤ J ^ (-1 / 2 : ℝ) := by
  have h1 : H * Real.exp x ≤ Real.exp t * Real.exp (-t ^ 2) :=
    mul_le_mul (hH.trans (by linarith [Real.add_one_le_exp t])) (Real.exp_le_exp.2 hx)
      (Real.exp_nonneg _) (Real.exp_nonneg _)
  have h2 : Real.exp t * Real.exp (-t ^ 2) ≤ Real.exp (-t) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h3 : J⁻¹ ≤ J ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le w513829 (by norm_num)
  linarith

private theorem w241281 {u : ℕ} {J : ℝ} (w513829 : 1 ≤ J) (hu : (u : ℝ) ≤ Real.exp J) :
    ht ((u : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := by
  have h1 : ht ((u : ℤ), 1) ≤ J := by
    simp only [ht, Int.natAbs_natCast, Int.natAbs_one, Nat.cast_max, Nat.cast_one]
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_right _ _))]
    exact max_le hu (Real.one_le_exp (by linarith))
  calc ht ((u : ℤ), 1) ≤ J := h1
    _ = J ^ (1 : ℝ) := (Real.rpow_one J).symm
    _ ≤ J ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le w513829 (by norm_num)

namespace w062365
variable {A : v746865} {d : v622112 A} {n : ℕ} {S : w361980 d n} {b C : ℕ} {J t : ℝ} {Q : ℕ}

theorem w445529 (h : w062365 S b C J t Q) :
    (w942212 S b J t Q).w007501 := by
  obtain ⟨-, -, w273730, -, w674138, -, -, w878374, -⟩ := w466854.w855664
  obtain ⟨-, -, -, -, -, -, -, -, -, -, w546358, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w946861,
    -⟩ := w982958.w485728
  obtain ⟨-, -, -, -, -, -, -, w645205, -, -, -, -, w644084, -⟩ := w464206
  have hN := h.w322204
  obtain ⟨w747676, -, -, -, w354342⟩ := h.w483221
  set K := w942212 S b J t Q
  have w951890 : (100 : ℝ) ≤ Q := hN.w768790
  have w146387 : (1 : ℝ) ≤ Q := by linarith
  have w146675 : (0 : ℝ) < (Q : ℝ) ^ 60 := by positivity
  have w717004 : ∀ i, i ≤ 200 → (Q : ℝ) ^ i ≤ t := fun i hi =>
    (pow_le_pow_right₀ w146387 hi).trans h.w115822
  have w038255 : (1 : ℝ) ≤ t := by linarith
  have w942730 : (K.k : ℝ) = (Q : ℝ) ^ 122 := by simp [K, w942212]
  have w666504 : (K.k : ℝ) ≤ t := w942730 ▸ w717004 122 (by norm_num)
  have w053627 : 2 ≤ K.k := hN.nodes.1
  have w306636 : 0 < K.k := by omega
  have w578897 : (1 : ℝ) ≤ K.k := by exact_mod_cast w306636
  have hJ1 : (1 : ℝ) ≤ J := hN.w388164
  have hρ : (K.ρ₀ : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
  have w605702 : t ^ b ≤ K.w014017 := by
    change t ^ b ≤ (S.lam : ℝ)
    rw [h.num.lam]
    exact Nat.le_ceil _
  have hE : K.w717789 60 = K.w014017 / (Q : ℝ) ^ 60 := rfl
  have w376869 : 8 * (Q : ℝ) ^ 60 ≤ t := by
    have e : (Q : ℝ) ^ 61 = (Q : ℝ) ^ 60 * Q := by ring
    nlinarith [w717004 61 (by norm_num)]
  have w036682 : 2 + √(12 * (K.ρ₀ : ℝ) + 8) ≤ K.w717789 60 :=
    hE ▸ w579615 h.w641148.w376248 (one_le_pow₀ w146387) w376869 w605702 hρ
  have w032394 : K.w717789 60 + 1 + K.w014017 * √(n / K.k) ≤ 2 * K.w717789 60 := by
    have hnk : (n : ℝ) * (4 * ((Q : ℝ) ^ 60) ^ 2) ≤ K.k := by
      have hn : (n : ℝ) ≤ Q := hN.w553468
      have w308558 : (0 : ℝ) < (Q : ℝ) ^ 120 := by positivity
      rw [w942730, show ((Q : ℝ) ^ 60) ^ 2 = (Q : ℝ) ^ 120 by ring,
        show (Q : ℝ) ^ 122 = (Q : ℝ) ^ 120 * (Q * Q) by ring]
      nlinarith [mul_le_mul hn (by linarith : (4 : ℝ) ≤ Q) (by norm_num) (by linarith)]
    have w802162 : t ≤ t ^ b := le_self_pow₀ w038255 (by have := h.w641148.w376248; omega)
    have h2 : 2 * (Q : ℝ) ^ 60 ≤ K.w014017 := by linarith
    have := w674176 w146675 (by positivity) hnk h2
    rw [hE]
    linarith
  intro σ _ _ Z z α γ a y w660186
  have hfin : A.w152852 y := w660186.rep.1.1
  obtain ⟨F⟩ := w273730 Z z α γ y K.ρ₀ K.k K.k (fun v : Fin K.k => -((v : ℕ) : ℤ) - 1) 0 w660186.w024166
    w660186.ne (fun v w e => Fin.ext (by simpa using e))
    (fun v => by have := v.isLt; rw [abs_le]; constructor <;> omega) w306636 hfin w660186.w456294.1
  have w112801 : ∀ u : ℕ, F.v732368 ((u : ℤ), 1) := fun u =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by dsimp only; omega⟩
  have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
    w660186.sum_le.trans ((w717004 28 (by norm_num)).trans (le_self_pow₀ w038255 (by norm_num)))
  have hnum := fun (u : ℕ) (hu : (u : ℝ) ≤ Real.exp J) =>
    w466854.w336556 F S b C J t a _ _ _ ((u : ℤ), 1) h.num h.w641148 h.w054410 w660186.ne w660186.w024166.1 hfin
      w660186.rep.2 hsum w660186.w903596 ⟨w306636, w666504.trans (le_self_pow₀ w038255 (by norm_num))⟩
      (w666504.trans (le_self_pow₀ w038255 (by norm_num))) hρ w660186.w456294.2 (w112801 u) (w241281 hJ1 hu)
  refine ⟨fun u => F.v368323 ((u : ℤ), 1), fun u hu => ?_, ?_⟩
  · have w328243 : z γ - z α ≤ -t ^ 2 := by
      have := w660186.w938749
      change z γ + t ^ 2 ≤ z α at this
      linarith
    have hπ : (K.k : ℝ) * Real.exp (z γ - z α) ≤ K.π := w734379 w747676 hJ1 w354342 w666504 w328243
    obtain ⟨-, hD, -, hrep⟩ := hnum u hu
    have fib := w674138 F S ((u : ℤ), 1) hfin (w112801 u)
    have w534835 := w946861 S _ _ _ _ _ _ (K.k : ℝ≥0) hrep
    rw [smul_inv_smul₀ (by exact_mod_cast w306636.ne' : (K.k : ℝ≥0) ≠ 0)] at w534835
    refine ⟨⟨fib.1, fib.2.1.mono (by have := hN.nodes.2.1; omega), hD.trans ?_⟩, ?_⟩
    · change J ^ 2 ≤ ((2 : ℕ) : ℝ) * J ^ 2
      push_cast
      nlinarith [sq_nonneg J]
    · refine w546358 S _ _ _ _ _ _ _ _ _ w534835 ?_ ?_ ?_
      · rw [NNReal.coe_natCast]
        exact mul_le_mul_of_nonneg_left w032394 (Nat.cast_nonneg _)
      · push_cast
        linarith
      · change ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        push_cast
        linarith [pow_le_pow_right₀ hJ1 (by norm_num : 5 ≤ 6)]
  · obtain ⟨τ₀, w551961, w441409, w408700⟩ := w878374 F S hfin w053627 fun v => by omega
    have w446516 : F.w247197 S ≤ J ^ (3 / 2 : ℝ) := (hnum 0 (by simpa               using (Real.exp_pos J).le)).1
    have w892596 := w644084 S τ₀ (J ^ (3 / 2 : ℝ)) 1 w551961 one_pos fun s          => (w441409 s).trans w446516
    have hμ : 2 * J ^ (3 / 2 : ℝ) / 1 ≤ K.μ := by
      have h1 : J ^ (3 / 2 : ℝ) ≤ J ^ 2 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      have h2 : (2 : ℝ) ≤ J ^ 4 :=
        le_trans (by linarith [h.w641148.w310904]) (le_self_pow₀ hJ1                (by norm_num))
      change _ ≤ J ^ 6
      rw [div_one, show J ^ 6 = J ^ 2 * J ^ 4 by ring]
      nlinarith [sq_nonneg J]
    have hX : w225675 (F.v368323 (0, 1)).w219048 / K.k ≤ K.ρ₀ := by
      rw [div_le_iff₀ (by positivity)]
      have := w339620.w257955 (w674138 F S (0, 1) hfin (w112801 0)).2.1
      push_cast at this
      linarith
    refine w645205 S _ _ _ _ w892596 hμ fun q _ hq m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have w573381 : padicValInt (q : ℕ) (((q : ℕ) ^ m : ℕ) : ℤ) = m := by
        have := Fact.mk q.2
        rw [padicValInt.of_nat, padicValNat.prime_pow]
      have hs := w408700 q ((q : ℕ) ^ m) (pow_pos q.2.pos m)
      simp only [w573381, NNReal.coe_natCast] at hs
      exact hs.trans (w414485 (Nat.one_le_cast.2 hm) w578897 hX                     (Nat.cast_nonneg _) hq w036682)

end w062365

end w403962.w816080
