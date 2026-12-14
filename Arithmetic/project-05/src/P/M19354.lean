module

public import P.M29757

public section

namespace w387988

open w351061

private lemma w100520 (hmul : ∀ m n : ℕ, w856042 (m * n) ≤ w856042 m * w856042 n) (x y w : ℤ) :
    w325333 (x * y * w) ≤ w325333 x * w325333 y * w325333 w := by
  simp only [w325333, Int.natAbs_mul]
  exact (hmul _ _).trans (Nat.mul_le_mul_right _ (hmul _ _))

private lemma w910190 (w062432 : w443720) (hprim : w178581) {z r c : ℤ}
    {d n : ℕ} (hd : 1 ≤ d) (hz : z ≠ 0) (hr : r ≠ 0) (hc : c ≠ 0)
    (h : z ^ d + r = c * (n.factorial : ℤ)) :
    Int.gcd (z ^ d) r * w325333 (z ^ d / (Int.gcd (z ^ d) r : ℤ) * (r / (Int.gcd (z ^ d) r : ℤ)) *
      (-(c * (n.factorial : ℤ)) / (Int.gcd (z ^ d) r : ℤ))) ≤
        z.natAbs * r.natAbs * (c.natAbs * 4 ^ n) := by
  obtain ⟨hmul, w462571, hle, hmono⟩ := w062432
  have hga : (Int.gcd (z ^ d) r : ℤ) ∣ z ^ d := Int.gcd_dvd_left ..
  have hgb : (Int.gcd (z ^ d) r : ℤ) ∣ r := Int.gcd_dvd_right ..
  have w783857 : (Int.gcd (z ^ d) r : ℤ) ∣ -(c * (n.factorial : ℤ)) := by
    rw [dvd_neg, ← h]
    exact dvd_add hga hgb
  have w621878 : -(c * (n.factorial : ℤ)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero hc (by exact_mod_cast n.factorial_ne_zero))
  have h₁ : w325333 (z ^ d / (Int.gcd (z ^ d) r : ℤ)) ≤ z.natAbs :=
    calc w325333 (z ^ d / (Int.gcd (z ^ d) r : ℤ)) ≤ w325333 (z ^ d) :=
          hmono _ _ (Int.natAbs_dvd_natAbs.mpr (Int.ediv_dvd_of_dvd hga)) (by simp [hz])
      _ = w856042 z.natAbs := by rw [w325333, Int.natAbs_pow, w462571 _ _ hd]
      _ ≤ z.natAbs := hle _ (Int.natAbs_pos.mpr hz)
  have h₂ : Int.gcd (z ^ d) r * w325333 (r / (Int.gcd (z ^ d) r : ℤ)) ≤ r.natAbs := by
    have hq : r / (Int.gcd (z ^ d) r : ℤ) ≠ 0 := by
      intro h0
      exact hr (by rw [← Int.mul_ediv_cancel' hgb, h0, mul_zero])
    calc Int.gcd (z ^ d) r * w325333 (r / (Int.gcd (z ^ d) r : ℤ))
        ≤ Int.gcd (z ^ d) r * (r / (Int.gcd (z ^ d) r : ℤ)).natAbs :=
          Nat.mul_le_mul_left _ (hle _ (Int.natAbs_pos.mpr hq))
      _ = r.natAbs := by
          conv_rhs => rw [← Int.mul_ediv_cancel' hgb]
          rw [Int.natAbs_mul, Int.natAbs_natCast]
  have h₃ : w325333 (-(c * (n.factorial : ℤ)) / (Int.gcd (z ^ d) r : ℤ)) ≤ c.natAbs * 4 ^ n :=
    calc w325333 (-(c * (n.factorial : ℤ)) / (Int.gcd (z ^ d) r : ℤ))
        ≤ w325333 (-(c * (n.factorial : ℤ))) :=
          hmono _ _ (Int.natAbs_dvd_natAbs.mpr (Int.ediv_dvd_of_dvd w783857)) (by simpa using w621878)
      _ ≤ w856042 c.natAbs * w856042 n.factorial := by
          simpa [w325333, Int.natAbs_mul] using hmul c.natAbs n.factorial
      _ ≤ c.natAbs * 4 ^ n :=
          Nat.mul_le_mul (hle _ (Int.natAbs_pos.mpr hc))
            (hprim _ _ n.factorial_ne_zero fun p hp hpd => (hp.dvd_factorial).mp hpd)
  calc Int.gcd (z ^ d) r * w325333 (z ^ d / (Int.gcd (z ^ d) r : ℤ) *
        (r / (Int.gcd (z ^ d) r : ℤ)) * (-(c * (n.factorial : ℤ)) / (Int.gcd (z ^ d) r : ℤ)))
      ≤ Int.gcd (z ^ d) r * (w325333 (z ^ d / (Int.gcd (z ^ d) r : ℤ)) *
          w325333 (r / (Int.gcd (z ^ d) r : ℤ)) *
          w325333 (-(c * (n.factorial : ℤ)) / (Int.gcd (z ^ d) r : ℤ))) :=
        Nat.mul_le_mul_left _ (w100520 hmul _ _ _)
    _ = w325333 (z ^ d / (Int.gcd (z ^ d) r : ℤ)) *
          (Int.gcd (z ^ d) r * w325333 (r / (Int.gcd (z ^ d) r : ℤ))) *
          w325333 (-(c * (n.factorial : ℤ)) / (Int.gcd (z ^ d) r : ℤ)) := by ring
    _ ≤ z.natAbs * r.natAbs * (c.natAbs * 4 ^ n) := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃

private lemma w294231 {ε K M g R X : ℝ} (hε : 0 < ε) (hM : 0 < M) (hg : 1 ≤ g)
    (hR : 0 ≤ R) (hX : g * R ≤ X) (h : M ≤ K * g * R ^ (1 + ε)) : M ≤ K * X ^ (1 + ε) := by
  have hb : g * R ^ (1 + ε) ≤ X ^ (1 + ε) :=
    calc g * R ^ (1 + ε) ≤ g ^ (1 + ε) * R ^ (1 + ε) :=
          mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le hg (by linarith)) (by positivity)
      _ = (g * R) ^ (1 + ε) := (Real.mul_rpow (by positivity) hR).symm
      _ ≤ X ^ (1 + ε) := Real.rpow_le_rpow (by positivity) hX (by linarith)
  have hK : 0 ≤ K := by
    by_contra hK
    have := mul_nonpos_of_nonpos_of_nonneg (not_le.mp hK).le (by positivity : 0 ≤ g * R ^ (1 + ε))
    rw [← mul_assoc] at this
    linarith
  calc M ≤ K * (g * R ^ (1 + ε)) := by rwa [← mul_assoc]
    _ ≤ K * X ^ (1 + ε) := mul_le_mul_of_nonneg_left hb hK

theorem w704849 : w241412 := by
  intro w062432 hprim ε K hε hK z r c d n hd hz hr hc h
  have key := hK (z ^ d) r (-(c * (n.factorial : ℤ))) (by rw [← h]; ring) (pow_ne_zero _ hz) hr
    (neg_ne_zero.mpr (mul_ne_zero hc (by exact_mod_cast n.factorial_ne_zero)))
  have w775185 : |(z : ℝ)| ^ d ≤ ((max |z ^ d| (max |r| |-(c * (n.factorial : ℤ))|) : ℤ) : ℝ) := by
    rw [← abs_pow]
    exact_mod_cast le_max_left _ _
  have w083233 := (Nat.cast_le (α := ℝ)).mpr (w910190 w062432 hprim hd hz hr hc h)
  push_cast [Nat.cast_natAbs, Int.cast_abs] at w083233
  refine w294231 hε (pow_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hz)) _) ?_
    (Nat.cast_nonneg _) (w083233.trans_eq (by ring)) (w775185.trans key)
  exact_mod_cast Int.gcd_pos_of_ne_zero_right _ hr

end w387988
