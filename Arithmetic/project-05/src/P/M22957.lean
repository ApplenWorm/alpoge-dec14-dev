import P.M74246
import P.M66878

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099

theorem w765793 {J t k x : ℝ} (w513829 : 1 ≤ J) (ht : 3 ≤ t) (hk : k ≤ t)
    (w354342 : Real.exp (-t) ≤ J⁻¹) (hx : x ≤ -t ^ 2) : k * Real.exp x ≤ J ^ (-1 / 2 : ℝ) := by
  have w632629 : 0 < J := by linarith
  have h1 : Real.exp x ≤ Real.exp (-t) * Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h2 : t * Real.exp (-t) ≤ 1 := by
    have := Real.add_one_le_exp t
    calc t * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hi : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ w513829
  have w802658 : 0 ≤ J⁻¹ := inv_nonneg.2 w632629.le
  have h3 : J⁻¹ ≤ J ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le w513829 (by norm_num)
  have e0 := (Real.exp_pos (-t)).le
  calc k * Real.exp x ≤ t * Real.exp x := mul_le_mul_of_nonneg_right hk (Real.exp_pos x).le
    _ ≤ t * (Real.exp (-t) * Real.exp (-t) * Real.exp (-t)) := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = (t * Real.exp (-t)) * (Real.exp (-t) * Real.exp (-t)) := by ring
    _ ≤ 1 * (J⁻¹ * J⁻¹) := mul_le_mul h2 (mul_le_mul w354342 w354342 e0 w802658) (by positivity) zero_le_one
    _ ≤ J⁻¹ := by nlinarith
    _ ≤ _ := h3

theorem w793450 {J : ℝ} (w513829 : 9 ≤ J) (s : ℕ) (hs : (s : ℝ) ≤ Real.exp (3 * J)) :
    ht (-(s : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := by
  have w632629 : 0 < J := by linarith
  have e : ht (-(s : ℤ), 1) = Real.log ((max s 1 : ℕ) : ℝ) := by simp [ht]
  rw [e]
  have h3 : Real.log ((max s 1 : ℕ) : ℝ) ≤ 3 * J := by
    have hm : (1 : ℝ) ≤ ((max s 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right s 1
    rw [Real.log_le_iff_le_exp (by linarith), Nat.cast_max, Nat.cast_one]
    exact max_le hs (Real.one_le_exp (by linarith))
  have h32 : J ^ (3 / 2 : ℝ) = J * √J := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add w632629, Real.rpow_one, Real.sqrt_eq_rpow]
  have hsq : (3 : ℝ) ≤ √J := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  rw [h32]
  nlinarith

theorem w787509 {J t : ℝ} {k X : ℕ} (ht : 186 ≤ t) (w578897 : 1 ≤ k) (hk : (k : ℝ) ≤ t)
    (hX : (X : ℝ) ≤ J ^ (1 / 10 : ℝ)) (w687945 : t ^ 30 ≤ J ^ (1 / 10 : ℝ)) (w354342 : Real.exp (-t) ≤ J⁻¹)
    (w513829 : 1 ≤ J) : 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ J := by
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
  rcases Nat.eq_zero_or_pos X with w966046 | w437185
  · subst w966046
    have e : (186 : ℝ) * ((0 : ℕ) : ℝ) ^ 2 * Real.log (2 * k * ((0 : ℕ) : ℝ)) = 0 := by simp
    linarith
  have w215903 : (1 : ℝ) ≤ k := by exact_mod_cast w578897
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast w437185
  have w491674 : (1 : ℝ) ≤ 2 * k * X := by nlinarith
  have a1 : 2 * (k : ℝ) ≤ t * t := by nlinarith
  have a2 : 2 * (k : ℝ) * X ≤ t * t * w := mul_le_mul a1 hX (Nat.cast_nonneg _) (by positivity)
  have a3 : t * t * w ≤ w * w := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have w560602 : w * w ≤ w ^ 10 := by
    rw [← pow_two]
    exact pow_le_pow_right₀ hw1 (by norm_num)
  have w463900 : Real.log (2 * k * X) ≤ t :=
    (Real.log_le_log (by linarith) (by rw [w607588]; linarith)).trans w946225
  have w823810 : 0 ≤ Real.log (2 * k * X) := Real.log_nonneg w491674
  have w477819 : (X : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hX 2
  calc 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ 186 * w ^ 2 * t :=
        mul_le_mul (by linarith) w463900 w823810 (by positivity)
    _ ≤ t * w ^ 2 * t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (sq_nonneg w)) (by linarith)
    _ = t ^ 2 * w ^ 2 := by ring
    _ ≤ w * w ^ 2 := mul_le_mul_of_nonneg_right w342257 (sq_nonneg w)
    _ ≤ w ^ 10 := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ hw1 (by norm_num)
    _ = J := w607588.symm


namespace v479324
variable {A : v746865} {d : v622112 A} {n : ℕ} {K : v479324 d n}

theorem w046574 (h : K.w306008) (w605702 : (K.Q : ℝ) ^ 61 ≤ K.lam) (hk : (K.k : ℝ) = (K.Q : ℝ) ^ 122) :
    K.w485201 60 + 1 + K.S.lam * √(n / K.k) ≤ 2 * K.w485201 60 := by
  have w316004 : 1 ≤ K.w485201 61 := (one_le_div (h.w654653 61)).2 w605702
  have m := h.w059576 (i := 60) (j := 61) (by norm_num)
  have hQ := h.w654653 120
  have w264636 : (0 : ℝ) < 1 / (10 * (K.Q : ℝ) ^ 60) := div_pos one_pos (mul_pos (by norm_num) (h.w654653 60))
  have hsq : (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 = 1 / (100 * (K.Q : ℝ) ^ 120) := by ring
  have hq : (n : ℝ) / K.k ≤ (1 / (10 * (K.Q : ℝ) ^ 60)) ^ 2 := by
    rw [hsq, hk, div_le_div_iff₀ (h.w654653 122) (mul_pos (by norm_num) hQ)]
    calc (n : ℝ) * (100 * (K.Q : ℝ) ^ 120) ≤ K.Q * (K.Q * (K.Q : ℝ) ^ 120) :=
          mul_le_mul h.w719420 (mul_le_mul_of_nonneg_right h.w311877 hQ.le) (mul_pos (by norm_num) hQ).le h.w955518.le
      _ = 1 * (K.Q : ℝ) ^ 122 := by ring
  have hs : √((n : ℝ) / K.k) ≤ 1 / (10 * (K.Q : ℝ) ^ 60) :=
    (Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_sq w264636.le)
  have hl : K.S.lam * √((n : ℝ) / K.k) ≤ K.w485201 60 / 10 := by
    calc K.S.lam * √((n : ℝ) / K.k) ≤ K.S.lam * (1 / (10 * (K.Q : ℝ) ^ 60)) :=
          mul_le_mul_of_nonneg_left hs h.w885716.le
      _ = K.w485201 60 / 10 := by simp only [v479324.w485201]; ring
  linarith

end v479324

theorem w354219 : w660482 := by
  intro w763812 w982678 w003307 A d n S b C J t Q hpre
  have w193190 : v902892.w379816 := by have k := w763812.fib; unfold v902892.w767159 at k; casesm* _ ∧ _; assumption
  have w479898 : v902892.w780269 := by have k := w763812.fib; unfold v902892.w767159 at k; casesm* _ ∧ _; assumption
  have w674138 : v902892.w134188 := by have k := w763812.fib; unfold v902892.w767159 at k; casesm* _ ∧ _; assumption
  have w546358 : w422924 := by have k := w763812.rep; unfold w552555 at k; casesm* _ ∧ _; assumption
  have w946861 : w127549 := by have k := w763812.rep; unfold w552555 at k; casesm* _ ∧ _; assumption
  have hNF : v902892.w332632 := w763812.w587498
  have w312752 : v307400.w930921 := w763812.exact.w550517
  have hN := w003307 S b C J t Q hpre
  obtain ⟨w747676, w061305, -, htJ, w354342⟩ := w982678 S b C J t Q hpre
  set K := w997149 S b J t Q with hK
  have w146387 : (1 : ℝ) ≤ Q := by exact_mod_cast (le_trans (by norm_num) hpre.w118401 : 1 ≤ Q)
  have w717004 : ∀ i, i ≤ 200 → (Q : ℝ) ^ i ≤ t := fun i hi => (pow_le_pow_right₀ w146387 hi).trans hpre.w115822
  have w038255 : (1 : ℝ) ≤ t := by linarith
  have w942730 : (K.k : ℝ) = (Q : ℝ) ^ 122 := by show ((Q ^ 122 : ℕ) : ℝ) = _; push_cast; rfl
  have w666504 : (K.k : ℝ) ≤ t := w942730 ▸ w717004 122 (by norm_num)
  have w053627 : 2 ≤ K.k := hN.nodes.1
  have w306636 : 0 < K.k := by omega
  have w417636 : (Q : ℝ) ^ 60 ≤ J := hN.w144903
  have hJ1 : (1 : ℝ) ≤ J := (one_le_pow₀ w146387).trans w417636
  have w798810 : (9 : ℝ) ≤ J := by
    have w715732 : (100 : ℝ) ≤ Q := by exact_mod_cast hpre.w118401
    have := pow_le_pow_right₀ w146387 (by norm_num : 1 ≤ 60)
    rw [pow_one] at this
    linarith
  have w262862 : (K.Q : ℝ) ^ 61 ≤ K.lam :=
    (w717004 61 (by norm_num)).trans ((le_self_pow₀ w038255 (by norm_num)).trans w061305)
  intro σ _ _ Z z α γ a y w660186
  have hfin : A.w152852 y := w660186.w460362.1.1
  obtain ⟨F⟩ := w193190 Z z α γ y K.ρ₀ K.k K.k (fun v : Fin K.k => ((v : ℕ) : ℤ) + 1) 0 w660186.w024166 w660186.ne
    (fun v w e => Fin.ext (by simpa using e))
    (fun v => by
      have := v.isLt
      rw [abs_of_nonneg (by positivity)]
      omega)
    w306636 hfin w660186.w456294.1
  have w112801 : ∀ s : ℕ, F.v364617 (-(s : ℤ), 1) := fun s =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by dsimp only; omega⟩
  refine ⟨fun s => F.v892529 (-(s : ℤ), 1), fun s hs => ?_, fun s u G L a₀ hs hu hL => ?_⟩
  · have hπ : (K.k : ℝ) * Real.exp (z γ - z α) ≤ K.π := by
      have w328243 : z γ + t ^ 2 ≤ z α := w660186.w938749
      exact w765793 hJ1 (by linarith) w666504 w354342 (by linarith)
    have w774704 : ht (-(s : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := w793450 w798810 s hs
    have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
      w660186.sum.trans ((w717004 28 (by norm_num)).trans (le_self_pow₀ w038255 (by norm_num)))
    have w077346 : (K.k : ℝ) ≤ t ^ 9 := w666504.trans (le_self_pow₀ w038255 (by norm_num))
    have w409520 : (K.k : ℝ) ≤ t ^ 10 := w666504.trans (le_self_pow₀ w038255 (by norm_num))
    have hρ : (K.ρ₀ : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
    obtain ⟨-, hD, -, hrep⟩ := hNF F S b C J t a _ _ _ (-(s : ℤ), 1) hpre.num hpre.w641148 hpre.w054410 w660186.ne
      w660186.w024166.1 hfin w660186.w460362.2 hsum w660186.w281353 ⟨w306636, w077346⟩ w409520 hρ w660186.w456294.2 (w112801 s) w774704
    have fib := w674138 F S (-(s : ℤ), 1) hfin (w112801 s)
    have h2 := w946861 S _ _ _ _ _ _ (K.k : ℝ≥0) hrep
    rw [smul_inv_smul₀ (by exact_mod_cast w306636.ne' : (K.k : ℝ≥0) ≠ 0)] at h2
    refine ⟨⟨fib.1, fib.2.1.mono (by have := hN.nodes.2.1; omega), hD.trans ?_⟩, ?_⟩
    · show J ^ 2 ≤ ((2 : ℕ) : ℝ) * J ^ 2
      have := sq_nonneg J
      push_cast
      linarith
    · refine w546358 S _ _ _ _ _ _ _ _ _ h2 ?_ ?_ ?_
      · rw [NNReal.coe_natCast]
        exact mul_le_mul_of_nonneg_left (v479324.w046574 hN w262862 w942730) (Nat.cast_nonneg _)
      · push_cast
        linarith
      · have w022138 : J ^ 5 ≤ J ^ 6 := pow_le_pow_right₀ hJ1 (by norm_num)
        show ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        push_cast
        linarith
  · have w012489 : F.E.w932892 (0, 1) := by simpa [v385319] using w479898 F (0, 1) (by simpa using w112801 0)
    have w041592 : F.E.w932892 (((-(s : ℤ) : ℤ) : ℚ), 1) := by simpa [v385319] using w479898 F _ (w112801 s)
    obtain ⟨c, hc1, w009678, hc3⟩ := w312752 A d K.k F.E (-(s : ℤ)) u G L a₀ w053627 (by omega)
      (dvd_neg.2 (Int.natCast_dvd_natCast.2  hu)) w012489 w041592 hL
    refine ⟨c, hc1, w009678, ?_⟩
    have e0 : F.v892529 (-((0 : ℕ) : ℤ),     1) = F.E.v892529 (0, 1) := by simp [v902892.w194980.v892529, v385319]
    have w410163 : F.v892529 (-(s : ℤ), 1) = F.E.v892529 (((-(s : ℤ) : ℤ) : ℚ), 1) := by
      simp only [v902892.w194980.v892529, v385319, Int.cast_one]
    show (L : ℝ) * w175802.w862484 A u G     ((F.v892529 (-((0 : ℕ) : ℤ), 1)).step c)
        ((F.v892529 (-(s : ℤ), 1)).step      ((c : ℝ) - G * K.k)) ≤ K.k * d.D y - d.D (F.v892529 (-((0 : ℕ) : ℤ), 1)) + K.J
    rw [e0, w410163]
    refine hc3.trans ?_
    have hz : ∀ v, d.D (F.E.z v) = d.D y := fun v => by
      rw [F.w501155 v]
      exact d.w316874 (F.g v) hfin
    have w181890 : F.E.w492462 = K.k * K.ρ₀ := by
      simp only [w904492.v999155.w492462, F.range, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hX : ((K.k * K.ρ₀ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) := by
      have h1 : K.k * K.ρ₀ ≤ K.ρ := hN.nodes.2.1
      have h2 : (K.ρ : ℝ) ≤ J ^ (1 / 10 : ℝ) := Nat.floor_le (Real.rpow_nonneg (by linarith) _)
      exact (Nat.cast_le.2 h1).trans h2
    have w687945 : t ^ 30 ≤ J ^ (1 / 10 : ℝ) := (pow_le_pow_right₀ w038255 (by omega)).trans htJ
    have htail := w787509 (by linarith) w306636 w666504 hX w687945 w354342 hJ1
    have w439717 : K.J = J := rfl
    unfold v307400.w052118
    simp only [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w181890, F.w634693, w439717]
    linarith

end w439130.E.w816080
