module
public import P.M29757

public section

namespace w387988

open w351061

private theorem w383970 {A B C u v w : ℤ}
    (hgcd : Int.gcd (Int.gcd u v) w = 1) (heq : A * u + B * v = C * w) :
    (Int.gcd (A * u) (B * v) : ℤ) ∣ A * B * C := by
  have hu : (Int.gcd (A * u) (B * v) : ℤ) ∣ A * u := Int.gcd_dvd_left _ _
  have w573381 : (Int.gcd (A * u) (B * v) : ℤ) ∣ B * v := Int.gcd_dvd_right _ _
  have hw : (Int.gcd (A * u) (B * v) : ℤ) ∣ C * w := heq ▸ dvd_add hu w573381
  obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  rw [Int.gcd_eq_gcd_ab u v] at hxy
  have w472866 : A * B * C = A * u * (B * C * x * u.gcdA v) + B * v * (A * C * x * u.gcdB v) +
      C * w * (A * B * y) := by
    linear_combination (-(A * B * C)) * hxy
  rw [w472866]
  exact dvd_add (dvd_add (hu.mul_right _) (w573381.mul_right _)) (hw.mul_right _)

private theorem w820889 (h : w443720) (x y : ℤ) :
    w325333 (x * y) ≤ w325333 x * w325333 y := by
  unfold w325333
  rw [Int.natAbs_mul]
  exact h.1 _ _

private theorem w091726 {x g : ℤ} (hg : g ∣ x) : x / g ∣ x :=
  ⟨g, (Int.ediv_mul_cancel hg).symm⟩

private theorem w118920 (w491845 : w418395) {k : ℕ} (hk : 1 ≤ k) {x : ℤ} {M : ℝ}
    (hx : w223414 k x.natAbs) (hM : |(x : ℝ)| ≤ M) : (w325333 x : ℝ) ≤ M ^ ((1 : ℝ) / k) := by
  have w462571 : ((w325333 x : ℝ)) ^ k ≤ M := by
    calc (w325333 x : ℝ) ^ k ≤ (x.natAbs : ℝ) := by exact_mod_cast w491845 k _ hx
      _ = |(x : ℝ)| := by simp [Nat.cast_natAbs]
      _ ≤ M := hM
  calc (w325333 x : ℝ) = ((w325333 x : ℝ) ^ k) ^ ((1 : ℝ) / k) := by
        rw [one_div, Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega)]
    _ ≤ M ^ ((1 : ℝ) / k) := by gcongr

theorem w418046 : w345008 := by
  intro w062432 w491845 ε K hε hK A B C u v w p q r hp hq hr h0 hgcd hu w573381 hw heq
  have w264725 := h0
  simp only [mul_ne_zero_iff] at w264725
  obtain ⟨⟨⟨⟨⟨hA, hB⟩, hC⟩, hu0⟩, w961853⟩, hw0⟩ := w264725
  have w472866 : A * B * C ≠ 0 := mul_ne_zero (mul_ne_zero hA hB) hC
  have key := hK (A * u) (B * v) (-(C * w)) (by linear_combination heq) (mul_ne_zero hA hu0)
    (mul_ne_zero hB w961853) (neg_ne_zero.mpr (mul_ne_zero hC hw0))
  set g : ℕ := Int.gcd (A * u) (B * v)
  set M : ℝ := max |(A : ℝ) * u| (max |(B : ℝ) * v| |(C : ℝ) * w|) with w357003
  set X : ℝ := |(A : ℝ) * B * C| with hX
  set S : ℝ := (1 : ℝ) / p + 1 / q + 1 / r with hS
  have hmax : ((max |A * u| (max |B * v| |-(C * w)|) : ℤ) : ℝ) = M := by
    simp [w357003, abs_neg]
  rw [hmax] at key
  have w372577 : (g : ℤ) ∣ A * B * C := w383970 hgcd heq
  have w711106 : (g : ℝ) ≤ X := by
    have h := Nat.le_of_dvd (Int.natAbs_pos.mpr w472866) (Int.natAbs_dvd_natAbs.mpr w372577)
    rw [Int.natAbs_natCast] at h
    calc (g : ℝ) ≤ ((A * B * C).natAbs : ℝ) := by exact_mod_cast h
      _ = X := by simp [hX, Nat.cast_natAbs]
  have hX1 : 1 ≤ X := by
    have h : (1 : ℤ) ≤ |A * B * C| := Int.one_le_abs w472866
    simp only [hX]
    exact_mod_cast h
  have w450696 : |(u : ℝ)| ≤ M := by
    have h : (1 : ℝ) ≤ |(A : ℝ)| := by exact_mod_cast Int.one_le_abs hA
    calc |(u : ℝ)| ≤ |(A : ℝ)| * |(u : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) h
      _ = |(A : ℝ) * u| := (abs_mul _ _).symm
      _ ≤ M := le_max_left _ _
  have w230514 : |(v : ℝ)| ≤ M := by
    have h : (1 : ℝ) ≤ |(B : ℝ)| := by exact_mod_cast Int.one_le_abs hB
    calc |(v : ℝ)| ≤ |(B : ℝ)| * |(v : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) h
      _ = |(B : ℝ) * v| := (abs_mul _ _).symm
      _ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have w777156 : |(w : ℝ)| ≤ M := by
    have h : (1 : ℝ) ≤ |(C : ℝ)| := by exact_mod_cast Int.one_le_abs hC
    calc |(w : ℝ)| ≤ |(C : ℝ)| * |(w : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) h
      _ = |(C : ℝ) * w| := (abs_mul _ _).symm
      _ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have w646646 : 0 < M := lt_of_lt_of_le (by simpa using hu0) w450696
  have hga : (g : ℤ) ∣ A * u := Int.gcd_dvd_left _ _
  have hgb : (g : ℤ) ∣ B * v := Int.gcd_dvd_right _ _
  have w783857 : (g : ℤ) ∣ -(C * w) := dvd_neg.mpr (heq ▸ dvd_add hga hgb)
  have w201026 : w325333 (A * u / g * (B * v / g) * (-(C * w) / g)) ≤
      (A * B * C).natAbs * w325333 u * w325333 v * w325333 w := by
    have hdvd : A * u / g * (B * v / g) * (-(C * w) / g) ∣ A * B * C * u * v * w := by
      rw [show A * B * C * u * v * w = -(A * u * (B * v) * (-(C * w))) by ring, dvd_neg]
      exact mul_dvd_mul (mul_dvd_mul (w091726 hga) (w091726 hgb)) (w091726 w783857)
    calc _ ≤ w325333 (A * B * C * u * v * w) :=
          w062432.2.2.2 _ _ (Int.natAbs_dvd_natAbs.mpr hdvd) (Int.natAbs_ne_zero.mpr h0)
      _ ≤ w325333 (A * B * C) * w325333 u * w325333 v * w325333 w :=
          (w820889 w062432 _ _).trans (Nat.mul_le_mul_right _ ((w820889 w062432 _ _).trans
            (Nat.mul_le_mul_right _ (w820889 w062432 _ _))))
      _ ≤ (A * B * C).natAbs * w325333 u * w325333 v * w325333 w := by
          gcongr
          exact w062432.2.2.1 _ (Int.natAbs_pos.mpr w472866)
  set R : ℝ := (w325333 (A * u / g * (B * v / g) * (-(C * w) / g)) : ℝ) with w726349
  have hR : R ≤ X * M ^ S := by
    calc R ≤ ((A * B * C).natAbs : ℝ) * w325333 u * w325333 v * w325333 w := by
          rw [w726349]
          exact_mod_cast w201026
      _ ≤ X * M ^ ((1 : ℝ) / p) * M ^ ((1 : ℝ) / q) * M ^ ((1 : ℝ) / r) := by
          rw [show ((A * B * C).natAbs : ℝ) = X by simp [hX, Nat.cast_natAbs]]
          gcongr
          · exact w118920 w491845 hp hu w450696
          · exact w118920 w491845 hq w573381 w230514
          · exact w118920 w491845 hr hw w777156
      _ = X * M ^ S := by rw [hS, Real.rpow_add w646646, Real.rpow_add w646646]; ring
  have hK0 : 0 < K := by
    by_contra h
    have hneg : K * g * R ^ (1 + ε) ≤ 0 := by
      rw [mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (by positivity)
    linarith
  have w467552 : R ^ (1 + ε) ≤ X ^ (1 + ε) * M ^ (S * (1 + ε)) := by
    calc R ^ (1 + ε) ≤ (X * M ^ S) ^ (1 + ε) := by gcongr
      _ = X ^ (1 + ε) * M ^ (S * (1 + ε)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul w646646.le]
  have w625586 : M ≤ K * X ^ (2 + ε) * M ^ ((1 + ε) * S) := by
    calc M ≤ K * g * R ^ (1 + ε) := key
      _ ≤ K * X * (X ^ (1 + ε) * M ^ (S * (1 + ε))) := by gcongr
      _ = K * X ^ (2 + ε) * M ^ ((1 + ε) * S) := by
          rw [show (2 : ℝ) + ε = 1 + (1 + ε) by ring, Real.rpow_add (by linarith : 0 < X) 1 (1 + ε),
            Real.rpow_one, mul_comm S]
          ring
  rw [Real.rpow_sub w646646, Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos w646646 _)]
  exact w625586

end w387988
