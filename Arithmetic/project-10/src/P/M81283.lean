module
public import P.M54080

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma w456757 {n m : ℕ} {q : ℚ} {k : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    (hq : q ≠ 0) (hk : (m : ℚ) * q = k)
    (w573381 : ∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p q) :
    n ∣ k.natAbs := by
  have w532320 : k ≠ 0 := by
    rintro rfl
    have : (m : ℚ) * q ≠ 0 := mul_ne_zero (by exact_mod_cast hm) hq
    exact this (by exact_mod_cast hk)
  rw [← Nat.factorization_le_iff_dvd hn (Int.natAbs_ne_zero.mpr w532320), Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    by_cases hpn : p ∣ n
    · have := Fact.mk hp
      have h1 := w573381 p hp hpn
      have h2 : padicValRat p k = padicValRat p m + padicValRat p q := by
        rw [← hk, padicValRat.mul (by exact_mod_cast hm) hq]
      rw [padicValRat.of_int, padicValRat.of_nat] at h2
      have h3 : padicValInt p k = padicValNat p k.natAbs := rfl
      omega
    · rw [padicValNat.eq_zero_of_not_dvd hpn]
      exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma w454904 {M : ℝ} (hM : 1 ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    log (2 * M) ^ 2 ≤ 16 * 2 ^ (δ / 2) / δ ^ 2 * M ^ (δ / 2) := by
  have hX : 0 ≤ log (2 * M) := log_nonneg (by linarith)
  have h := log_le_rpow_div (x := 2 * M) (ε := δ / 4) (by linarith) (by positivity)
  have he : δ / 4 * ((2 : ℕ) : ℝ) = δ / 2 := by push_cast; ring
  have hsq : ((2 * M) ^ (δ / 4)) ^ 2 = 2 ^ (δ / 2) * M ^ (δ / 2) := by
    rw [← rpow_natCast, ← rpow_mul (by linarith), he, mul_rpow (by norm_num) (by linarith)]
  calc log (2 * M) ^ 2 ≤ ((2 * M) ^ (δ / 4) / (δ / 4)) ^ 2 := pow_le_pow_left₀ hX h 2
    _ = 16 / δ ^ 2 * ((2 * M) ^ (δ / 4)) ^ 2 := by field_simp; ring
    _ = 16 * 2 ^ (δ / 2) / δ ^ 2 * M ^ (δ / 2) := by rw [hsq]; ring

private lemma w529243 {l : ℕ} (hl : 2 ≤ l) {a : ℤ} (h : a ^ 2 ≤ 4 * l) :
    0 < (l : ℤ) + 1 - a ∧ (l : ℤ) + 1 - a ≤ 3 * l := by
  have hl' : (2 : ℤ) ≤ l := by exact_mod_cast hl
  constructor
  · by_contra hc
    nlinarith
  · by_contra hc
    nlinarith

private lemma w907816 {W : WeierstrassCurve ℤ} {l : ℕ} (hl : l.Prime)
    (hΔ : W.Δ ≠ 0) (h : (l : ℤ) ∣ W.Δ) : l ∣ w445573 W := by
  have hmem : l ∈ W.Δ.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hl, Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr hΔ⟩
  unfold w445573 w537826
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hmem)
  split_ifs
  · exact dvd_pow_self l two_ne_zero
  · exact dvd_rfl

private lemma w726950 {M : ℝ} (hM : 1 ≤ M) (n : ℕ) :
    log (2 * M) ^ 2 ≤ 32 * ((n : ℝ) + 1) ^ 2 * M ^ (1 / ((n : ℝ) + 1) / 2) := by
  set δ : ℝ := 1 / ((n : ℝ) + 1) with hδ
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have w522544 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; linarith
  have h := w454904 hM w522544
  have h2 : (2 : ℝ) ^ (δ / 2) ≤ 2 := by
    calc (2 : ℝ) ^ (δ / 2) ≤ 2 ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := rpow_one 2
  have heq : 16 * 2 ^ (δ / 2) / δ ^ 2 = 16 * 2 ^ (δ / 2) * ((n : ℝ) + 1) ^ 2 := by
    rw [hδ]
    field_simp
  rw [heq] at h
  have hMp : 0 ≤ M ^ (δ / 2) := by positivity
  have hn2 : 0 ≤ ((n : ℝ) + 1) ^ 2 := by positivity
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (mul_nonneg hn2 hMp)]

theorem w411077 : w464558 := by
  intro w871141 lc C P w998263 hCoeff w394798 w683739 w661867 w634210 w201916 w313618 w147258 n W L M f G θ hW hG hθ
    Ω w976298 r hr w417284 q hq w190203
  set δ : ℝ := 1 / ((n : ℝ) + 1) with w930953
  have hδ : 0 < δ := by positivity
  have hidx : (1 : ℝ) / (((4 * n + 3 : ℕ) : ℝ) + 1) = δ / 4 := by
    rw [w930953]
    push_cast
    field_simp
    ring
  obtain ⟨hΔ, w159613, hL, hM, hf⟩ := hW
  set a : ℕ → ℤ := ⇑(W.baseChange ℚ).LFunction with ha
  have hE : w352087 W a := w998263 W hΔ w159613
  have hR : w041862 a := hCoeff W a hE
  obtain ⟨c, hc1, w772902, w860387⟩ := w661867 W L M f a hΔ hL hM hE hf
  obtain ⟨l, w159769, w104236, w448414⟩ := w201916 M hM
  have hNM : w445573 W ∣ M := w683739 W M f a hΔ hE hf
  have w972350 : ¬ (l : ℤ) ∣ W.Δ := fun h => w104236 (dvd_trans (w907816 w159769 hΔ h) hNM)
  obtain ⟨γ, hγ, w458507⟩ := w634210 W M l f a G hM hE hf hG w159769 w104236 w972350
  obtain ⟨w217079, w669565⟩ := w529243 w159769.two_le ((w394798 W l w159769).1 w972350)
  set t : ℤ := (l : ℤ) + 1 - w083312 W l with ht
  have hmem := w860387 γ hγ I
  rw [← w458507] at hmem
  have w688553 : (((c : ℝ) * t * r * Ω : ℝ) : ℂ) ∈ L.lattice := by
    convert hmem using 1
    rw [hr]
    push_cast
    ring
  obtain ⟨k, hk⟩ := (w976298 _).mp w688553
  have w286259 : Ω ≠ 0 := by
    rintro rfl
    apply w417284
    rw [hr]
    simp
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply w417284
    rw [hr]
    simp
  have w942730 : (c : ℝ) * t * r = k := mul_right_cancel₀ w286259 (by rw [hk])
  set m : ℕ := c * t.toNat with hm
  have hmt : (m : ℤ) = c * t := by
    rw [hm]
    push_cast
    rw [Int.toNat_of_nonneg w217079.le]
  have w944736 : (m : ℝ) = c * t := by exact_mod_cast hmt
  have hm0 : m ≠ 0 := by
    rw [hm]
    exact Nat.mul_ne_zero (by omega) (by omega)
  have w699658 : (m : ℚ) * r = k := by
    have : ((m : ℚ) : ℝ) * (r : ℝ) = ((k : ℚ) : ℝ) := by
      push_cast
      rw [w944736]
      exact w942730
    exact_mod_cast this
  have hdvd := w456757 w190203 hm0 hr0 w699658 hq
  have w532320 : k ≠ 0 := by
    rintro rfl
    have : (m : ℚ) * r ≠ 0 := mul_ne_zero (by exact_mod_cast hm0) hr0
    exact this (by rw [w699658]; simp)
  have w912812 : (q : ℝ) ≤ |(k : ℝ)| := by
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr w532320) hdvd
    have h2 : (q : ℤ) ≤ |k| := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    exact_mod_cast h2
  have w875819 : ‖G 1‖ = |(r : ℝ)| * |Ω| := by
    rw [hr, norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have w461513 : 0 < |Ω| := abs_pos.mpr w286259
  have w327929 : (q : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := by
    have w815056 : |(k : ℝ)| = m * |(r : ℝ)| := by
      rw [← w942730, ← w944736, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have w787410 : |Ω| ≠ 0 := w461513.ne'
    have heq : (m : ℝ) * ‖G 1‖ * |Ω|⁻¹ = |(k : ℝ)| := by
      rw [w875819, w815056]
      field_simp
    rw [heq]
    exact w912812
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have w646646 : (0 : ℝ) < M := by linarith
  have hmb : (m : ℝ) ≤ 3 * w871141 * lc * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) := by
    have w000344 : (t : ℝ) ≤ 3 * l := by exact_mod_cast w669565
    have w005232 : (c : ℝ) * l ≤ (w871141 * log (2 * M)) * (lc * log (2 * M)) :=
      mul_le_mul w772902 w448414 (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by linarith)))
    have w463900 := w726950 hM1 n
    rw [w944736]
    calc (c : ℝ) * t ≤ c * (3 * l) := mul_le_mul_of_nonneg_left w000344 (Nat.cast_nonneg _)
      _ = 3 * (c * l) := by ring
      _ ≤ 3 * ((w871141 * log (2 * M)) * (lc * log (2 * M))) := by linarith
      _ = 3 * w871141 * lc * log (2 * M) ^ 2 := by ring
      _ ≤ 3 * w871141 * lc * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_left w463900 (by positivity)
  have w075897 : ‖G 1‖ ≤ C 0 (4 * n + 3) * (M : ℝ) ^ (θ + δ / 4) := by
    have := w313618 0 (4 * n + 3) M f a G θ hM hf hE.2.1 hR hG hθ
    rwa [iteratedDeriv_zero, hidx] at this
  have w729679 : (w445573 W : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd hM hNM
  have hN1 : (1 : ℝ) ≤ w445573 W := by
    have := Nat.pos_of_dvd_of_pos hNM hM
    exact_mod_cast this
  have w971946 : |Ω|⁻¹ ≤ P (4 * n + 3) * (M : ℝ) ^ (1 / 2 + δ / 4) := by
    have w119982 : (Ω : ℂ) ∈ L.lattice := (w976298 Ω).mpr ⟨1, by simp⟩
    have h1 := (w147258 (4 * n + 3) W hΔ w159613).2 L hL (Ω : ℂ) w119982 (Complex.ofReal_ne_zero.mpr w286259)
    rw [Complex.norm_real, Real.norm_eq_abs, hidx] at h1
    have h2 : (M : ℝ) ^ (-(1 / 2 + δ / 4)) ≤ (w445573 W : ℝ) ^ (-(1 / 2 + δ / 4)) :=
      rpow_le_rpow_of_nonpos (by linarith) w729679 (by linarith)
    have h3 := h2.trans h1
    have w262441 : (M : ℝ) ^ (1 / 2 + δ / 4) * (M : ℝ) ^ (-(1 / 2 + δ / 4)) = 1 := by
      rw [← rpow_add w646646]
      simp
    calc |Ω|⁻¹ = (M : ℝ) ^ (1 / 2 + δ / 4) * (M : ℝ) ^ (-(1 / 2 + δ / 4)) * |Ω|⁻¹ := by
          rw [w262441, one_mul]
      _ ≤ (M : ℝ) ^ (1 / 2 + δ / 4) * (P (4 * n + 3) * |Ω|) * |Ω|⁻¹ := by gcongr
      _ = P (4 * n + 3) * (M : ℝ) ^ (1 / 2 + δ / 4) := by
          rw [mul_assoc, mul_assoc, mul_inv_cancel₀ w461513.ne', mul_one, mul_comm]
  have w462571 : (M : ℝ) ^ (1 / 2 + θ + δ) =
      (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (θ + δ / 4) * (M : ℝ) ^ (1 / 2 + δ / 4) := by
    rw [← rpow_add w646646, ← rpow_add w646646]
    congr 1
    ring
  have w153981 : (0 : ℝ) ≤ 3 * w871141 * lc * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) :=
    le_trans (Nat.cast_nonneg _) hmb
  unfold w047993
  push_cast
  calc (q : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := w327929
    _ ≤ (3 * w871141 * lc * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2))) *
          (C 0 (4 * n + 3) * (M : ℝ) ^ (θ + δ / 4)) *
          (P (4 * n + 3) * (M : ℝ) ^ (1 / 2 + δ / 4)) := by
        apply mul_le_mul (mul_le_mul hmb w075897 (norm_nonneg _) w153981) w971946
          (inv_nonneg.mpr w461513.le)
        exact mul_nonneg w153981 (le_trans (norm_nonneg _) w075897)
    _ = 96 * w871141 * lc * ((n : ℝ) + 1) ^ 2 * C 0 (4 * n + 3) * P (4 * n + 3) *
          (M : ℝ) ^ (1 / 2 + θ + δ) := by
        rw [w462571]
        ring

end w387988
