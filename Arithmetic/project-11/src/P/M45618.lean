import P.M33178

section

noncomputable section
namespace w403962.w820376.w552837

open PowerSeries in
private lemma w914985 {L : Type} [Field L] (P : Polynomial (PowerSeries L))
    {z₁ z₂ : PowerSeries L} {n : ℕ} (h₁ : X ∣ z₁) (h₂ : X ∣ z₂) (h : X ^ n ∣ z₁ - z₂) :
    X ^ (n + 1) ∣ z₁ ^ 2 * P.eval z₁ - z₂ ^ 2 * P.eval z₂ := by
  have e : z₁ ^ 2 * P.eval z₁ - z₂ ^ 2 * P.eval z₂ =
      (z₁ - z₂) * ((z₁ + z₂) * P.eval z₁) + z₂ ^ 2 * (P.eval z₁ - P.eval z₂) := by ring
  rw [e]
  refine dvd_add ?_ ?_
  · rw [pow_succ]
    exact mul_dvd_mul h (dvd_mul_of_dvd_left (dvd_add h₁ h₂) _)
  · rw [pow_succ']
    exact mul_dvd_mul (dvd_pow h₂ two_ne_zero) (h.trans (Polynomial.sub_dvd_eval_sub z₁ z₂ P))

open PowerSeries in
private lemma w526464 {L : Type} [Field L] {φ : PowerSeries L}
    (h : ∀ n, X ^ (n + 1) ∣ φ) : φ = 0 := by
  ext n
  simpa using X_pow_dvd_iff.mp (h n) n (Nat.lt_succ_self n)

open PowerSeries in
theorem w335155 : w107927 := by
  intro L _ G y hy hy'
  set a : PowerSeries L := C y
  set Q := Polynomial.taylor a G
  set u := G.derivative.eval a
  have hQa : constantCoeff (Q.coeff 0) = 0 := by
    rw [Polynomial.taylor_coeff_zero, ← Polynomial.eval_map_apply, constantCoeff_C]; exact hy
  have hu : constantCoeff u ≠ 0 := by
    rw [← Polynomial.eval_map_apply, ← Polynomial.derivative_map, constantCoeff_C]; exact hy'
  set v := u⁻¹
  have w573381 : v * u = 1 := PowerSeries.inv_mul_cancel u hu
  set K := Q - Polynomial.C (Q.coeff 0) - Polynomial.C (Q.coeff 1) * Polynomial.X
  have hK : Polynomial.X ^ 2 ∣ K := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    interval_cases d <;> simp [K, Polynomial.coeff_C, Polynomial.coeff_X]
  obtain ⟨P, hP⟩ := hK
  have hQ : ∀ z, Q.eval z = Q.coeff 0 + u * z + z ^ 2 * P.eval z := by
    intro z
    have e : Q = K + Polynomial.C (Q.coeff 0) + Polynomial.C (Q.coeff 1) * Polynomial.X := by
      simp only [K]; ring
    rw [e, hP]
    simp [Q, u, Polynomial.taylor_coeff_one]
    ring
  set S : PowerSeries L → PowerSeries L := fun z => -(v * (Q.coeff 0 + z ^ 2 * P.eval z))
  have w966046 : X ∣ Q.coeff 0 := X_dvd_iff.mpr hQa
  have w681511 : ∀ z, X ∣ z → X ∣ S z := fun z hz =>
    dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_add w966046
        (dvd_mul_of_dvd_left (dvd_pow hz two_ne_zero) _)) _)
  have hSd : ∀ z₁ z₂ n, X ∣ z₁ → X ∣ z₂ → X ^ n ∣ z₁ - z₂ → X ^ (n + 1) ∣ S z₁ - S z₂ := by
    intro z₁ z₂ n h₁ h₂ h
    have e : S z₁ - S z₂ = -(v * (z₁ ^ 2 * P.eval z₁ - z₂ ^ 2 * P.eval z₂)) := by
      simp only [S]; ring
    rw [e]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (w914985 P h₁ h₂ h) _)
  set z : ℕ → PowerSeries L := fun n => S^[n] 0
  have hzs : ∀ n, z (n + 1) = S (z n) := fun n => Function.iterate_succ_apply' S n 0
  have hz : ∀ n, X ∣ z n := by
    intro n
    induction n with
    | zero => exact dvd_zero _
    | succ n ih => rw [hzs]; exact w681511 _ ih
  have w424931 : ∀ n, X ^ n ∣ z (n + 1) - z n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hSd _ _ _ (hz (n + 1)) (hz n) ih
      rwa [← hzs (n + 1), ← hzs n] at h
  have w892588 : ∀ n m, n ≤ m → X ^ n ∣ z m - z n := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m hnm ih =>
      have e : z (m + 1) - z n = (z (m + 1) - z m) + (z m - z n) := by ring
      rw [e]
      exact dvd_add ((pow_dvd_pow X hnm).trans (w424931 m)) ih
  set ζ : PowerSeries L := mk fun j => coeff j (z (j + 1))
  have hlim : ∀ n, X ^ n ∣ ζ - z n := by
    intro n
    rw [X_pow_dvd_iff]
    intro m hm
    have h := X_pow_dvd_iff.mp (w892588 (m + 1) n hm) m (Nat.lt_succ_self m)
    rw [map_sub, sub_eq_zero] at h
    rw [map_sub, coeff_mk, h, sub_self]
  have hζ : X ∣ ζ := by
    have e : ζ = (ζ - z 1) + z 1 := by ring
    rw [e]
    exact dvd_add (by simpa using hlim 1) (hz 1)
  have hfix : S ζ = ζ := by
    rw [← sub_eq_zero]
    refine w526464 fun n => ?_
    have e : S ζ - ζ = (S ζ - S (z n)) - (ζ - z (n + 1)) := by rw [hzs]; ring
    rw [e]
    exact dvd_sub (hSd _ _ _ hζ (hz n) (hlim n)) (hlim (n + 1))
  refine ⟨ζ + a, ?_, ?_⟩
  · rw [← Polynomial.taylor_eval, hQ]
    have h : -(v * (Q.coeff 0 + ζ ^ 2 * P.eval ζ)) = ζ := hfix
    linear_combination (-u) * h - (Q.coeff 0 + ζ ^ 2 * P.eval ζ) * w573381
  · rw [map_add, X_dvd_iff.mp hζ, constantCoeff_C, zero_add]

end w403962.w820376.w552837
