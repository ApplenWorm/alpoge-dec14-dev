module
public import P.M61903

namespace w387988

open WeierstrassCurve

private lemma w739998 (w262360 : w524345) {A B : ℤ}
    (hd : w160820 A B ≠ 0) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {Q : w131508 A B}
    (hQ : ¬ w116991 p Q) (m : ℕ) : ¬ w116991 p (m • Q) := by
  have h0 : ¬ w116991 p (0 : w131508 A B) := fun h => h
  have hneg : ¬ w116991 p (-Q) := by
    simpa using w262360 A B hd p hp h5 0 Q h0 hQ
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    rw [succ_nsmul, ← sub_neg_eq_add]
    exact w262360 A B hd p hp h5 _ _ ih hneg

private lemma w384635 (w262360 : w524345)
    (w831488 : w459879) (hL2 : w050703) {A B : ℤ} (hd : w160820 A B ≠ 0)
    (hr : w102580 A B) {p : ℕ} (hp : p ∈ w284169 A B) (P : w131508 A B)
    (m : ℕ) : ¬ w116991 p (m • (58).factorial • P) := by
  simp only [w284169, Finset.mem_filter, Nat.mem_primeFactors] at hp
  obtain ⟨⟨hpp, hdvd, -⟩, h5, w022138⟩ := hp
  have w956047 : (p : ℤ) ∣ w160820 A B := Int.natCast_dvd.mpr hdvd
  by_cases hA : (p : ℤ) ∣ A
  · have h12 := hL2 A B hd p hpp h5 w956047 hA (hr p hpp) P
    obtain ⟨c, hc⟩ : 12 ∣ (58).factorial := Nat.dvd_factorial (by norm_num) (by norm_num)
    have he : m • (58).factorial • P = (m * c) • (12 • P) := by
      rw [smul_smul, smul_smul, hc]
      congr 1
      ring
    rw [he]
    exact w739998 w262360 hd hpp h5 h12 _
  · have hmul := w831488 A B hd p hpp h5 w956047 hA P
    obtain ⟨c, hc⟩ : (padicValInt p (w160820 A B) + 2).factorial ∣ (58).factorial :=
      Nat.factorial_dvd_factorial (by omega)
    have he : m • (58).factorial • P =
        (m * c) • ((padicValInt p (w160820 A B) + 2).factorial • P) := by
      rw [smul_smul, smul_smul, hc]
      congr 1
      ring
    rw [he]
    exact w739998 w262360 hd hpp h5 hmul _

private lemma w854392 (c : ℕ) :
    (160 * c + 2) * (160 * c + 2) ≤ 4 ^ (160 * c + 1) := by
  have h := Nat.lt_two_pow_self (n := 160 * c + 1)
  have h4 : (4 : ℕ) ^ (160 * c + 1) = 2 ^ (160 * c + 1) * 2 ^ (160 * c + 1) := by
    rw [← mul_pow]
    norm_num
  rw [h4]
  exact Nat.mul_le_mul h h

private lemma w917658 (c : ℕ) :
    160 * c * (160 * c + 2) + 2 ≤ (160 * c + 2) * (160 * c + 2) := by
  nlinarith

private lemma w144711 {N c j J w779472 w201609 S : ℝ} (hN : 160 * c * j + 2 ≤ N) (hc : 0 ≤ c)
    (hj : 0 ≤ j) (w513829 : 0 ≤ J) (hCf : w201609 ≤ c) (w749115 : J / 20 - w779472 ≤ S)
    (w291681 : N * (N - 1) / 2 * S ≤ w201609 * (4 * N) * j * J) : J ≤ 20 * N * |w779472| := by
  have hcj : 0 ≤ c * j := mul_nonneg hc hj
  have hN1 : 1 ≤ N - 1 := by nlinarith
  have ha : 0 ≤ N * (N - 1) / 2 := by nlinarith
  have w128625 : 0 < N := by linarith
  have h1 : N * (N - 1) / 2 * (J / 20 - w779472) ≤ c * (4 * N) * j * J := by
    calc N * (N - 1) / 2 * (J / 20 - w779472) ≤ N * (N - 1) / 2 * S :=
          mul_le_mul_of_nonneg_left w749115 ha
      _ ≤ w201609 * (4 * N) * j * J := w291681
      _ ≤ c * (4 * N) * j * J := by
        have : 0 ≤ (4 * N) * j * J := by positivity
        nlinarith
  have h2 : (N - 1) / 2 * (J / 20 - w779472) ≤ c * 4 * j * J := by
    have : N * ((N - 1) / 2 * (J / 20 - w779472)) ≤ N * (c * 4 * j * J) := by nlinarith
    exact le_of_mul_le_mul_left this w128625
  have hCs : (N - 1) / 2 * w779472 ≤ (N - 1) / 2 * |w779472| :=
    mul_le_mul_of_nonneg_left (le_abs_self w779472) (by linarith)
  have w371237 : 0 ≤ c * j * J := mul_nonneg hcj w513829
  have h3 : J / 40 ≤ (N - 1) / 2 * |w779472| := by nlinarith
  nlinarith [abs_nonneg w779472]

private lemma w139371 : w698008 = 160 * w768326 + 2 := rfl

private lemma w538044 (K : ℕ) :
    (w703920 K : ℝ) =
      20 * ((4 ^ (w698008 - 1) : ℕ) : ℝ) * (w910806 K : ℝ) := by
  rw [w703920]
  generalize w698008 - 1 = m
  push_cast
  ring

private lemma w582831 {K : ℕ} (w512847 : w902613)
    (w361707 : w664018 w768326) (w262360 : w524345) (w831488 : w459879)
    (hL2 : w050703) (w791115 : w647278 (w910806 K)) {A B : ℤ}
    (hd : w160820 A B ≠ 0) (hr : w102580 A B)
    (w513829 : (w703920 K : ℝ) < w444119 A B) {P : w131508 A B}
    (hP : IsOfFinAddOrder P) :
    addOrderOf P ≤ (58).factorial * (2 * 4 ^ w698008) := by
  have hJ' := w538044 K
  set c : ℕ := w768326 with w215133
  set j : ℕ := w698008 with w173466
  have hjc : j = 160 * c + 2 := w139371
  set n : ℕ := 4 ^ (j - 1) with w910356
  have hj1 : j - 1 = 160 * c + 1 := by omega
  have hnj : j * j ≤ n := by rw [w910356, hj1, hjc]; exact w854392 c
  set Q : w131508 A B := (58).factorial • P with w282223
  have hQ : IsOfFinAddOrder Q := hP.nsmul
  have w372449 : 0 < addOrderOf Q := hQ.addOrderOf_pos
  have w411500 : addOrderOf Q ≤ 2 * 4 ^ j := by
    by_contra hlt
    replace hlt := not_le.mp hlt
    let e := Fintype.equivFin (Fin j → Fin 4)
    have hcard : Fintype.card (Fin j → Fin 4) = 4 ^ j := by simp
    have hidx : ∀ b, (e b : ℕ) + 1 ≤ 4 ^ j := fun b => by
      have := (e b).isLt
      omega
    let w715738 : (Fin j → Fin 4) → w131508 A B := fun b => ((e b : ℕ) + 1) • Q
    have w713276 : ∀ b, w715738 b ≠ 0 := fun b =>
      nsmul_ne_zero_of_lt_addOrderOf (by omega) (by have := hidx b; omega)
    have hinj : Function.Injective (fun b => (w715738 b).xRep) := by
      intro b b' hxy
      rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxy with h | h
      · have h' : (e b : ℕ) + 1 = (e b' : ℕ) + 1 :=
          nsmul_injOn_Iio_addOrderOf (by have := hidx b; simp only [Set.mem_Iio]; omega)
            (by have := hidx b'; simp only [Set.mem_Iio]; omega) h
        exact e.injective (Fin.ext (by omega))
      · have h0 : ((e b : ℕ) + 1 + ((e b' : ℕ) + 1)) • Q = 0 := by
          rw [add_nsmul]
          exact eq_neg_iff_add_eq_zero.mp h
        have := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero h0)
        have := hidx b
        have := hidx b'
        omega
    have hT : ∀ p ∈ w284169 A B, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ w160820 A B ∧
        ∀ b (i : ℕ), ¬ w116991 p ((2 ^ i) • w715738 b) := by
      intro p hp
      have hp' := hp
      simp only [w284169, Finset.mem_filter, Nat.mem_primeFactors] at hp'
      refine ⟨hp'.1.1, hp'.2.1, Int.natCast_dvd.mpr hp'.1.2.1, fun b i => ?_⟩
      have he : (2 ^ i) • w715738 b = (2 ^ i * ((e b : ℕ) + 1)) • (58).factorial • P := by
        simp only [w715738, w282223, smul_smul]
        rw [mul_assoc]
      rw [he]
      exact w384635 w262360 w831488 hL2 hd hr hp P _
    have w291681 := w361707 A B hd j (by omega) w715738 w713276 hinj (w284169 A B) hT
    have w579418 : ∑ b, w633609 (w715738 b) = 0 :=
      Finset.sum_eq_zero fun b _ => (w512847 A B hd (w715738 b)).2 hQ.nsmul
    rw [w579418, mul_zero, zero_add] at w291681
    have h4 : (4 : ℝ) ^ j = 4 * (n : ℝ) := by
      rw [w910356]
      push_cast
      rw [← pow_succ', show j - 1 + 1 = j by omega]
    have w110434 : (4 : ℝ) ^ (j - 1) = (n : ℝ) := by rw [w910356]; push_cast; rfl
    rw [h4, w110434] at w291681
    have w815254 : 160 * c * j + 2 ≤ n := by
      have := w917658 c
      rw [← hjc] at this
      exact le_trans this hnj
    have w271105 : 160 * (c : ℝ) * (j : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast w815254
    have w632629 : 0 ≤ w444119 A B :=
      Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
    have w240261 := w144711 w271105 (Nat.cast_nonneg c) (Nat.cast_nonneg j) w632629 le_rfl
      (w791115 A B hd hr) w291681
    rw [abs_of_nonneg (Nat.cast_nonneg _)] at w240261
    linarith
  have hdvd : addOrderOf P ∣ (58).factorial * addOrderOf Q := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [mul_comm, ← smul_smul, ← w282223, addOrderOf_nsmul_eq_zero]
  exact (Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) w372449) hdvd).trans
    (Nat.mul_le_mul_left _ w411500)

private lemma w295253 (w512847 : w902613)
    (w691566 : w428677 w004530) (w395855 : w502032) {A B : ℤ}
    (hd : w160820 A B ≠ 0) {H : ℕ} (w513829 : w444119 A B ≤ H) {P : w131508 A B}
    (hP : IsOfFinAddOrder P) : addOrderOf P ≤ w072140 (w004530 * H) := by
  set s : Finset (w131508 A B) := (Finset.range (addOrderOf P)).image (fun k => k • P)
    with w333378
  have hcard : s.card = addOrderOf P := by
    rw [w333378, Finset.card_image_of_injOn, Finset.card_range]
    intro k hk k' hk' w058584
    exact nsmul_injOn_Iio_addOrderOf (by simpa using hk) (by simpa using hk') w058584
  have w244452 : ∀ Q ∈ s, Q.naiveHeight ≤ ((w004530 * H : ℕ) : ℝ) := by
    intro Q hQ
    rw [w333378, Finset.mem_image] at hQ
    obtain ⟨k, -, rfl⟩ := hQ
    have h0 : w633609 (k • P) = 0 := (w512847 A B hd (k • P)).2 hP.nsmul
    have hc := w691566 A B hd (k • P)
    rw [h0, zero_sub, abs_neg] at hc
    have w376869 : (w004530 : ℝ) = 8 := by norm_num [w004530]
    rw [w376869] at hc
    rw [Nat.cast_mul, w376869]
    have := le_abs_self (k • P).naiveHeight
    nlinarith
  rw [← hcard]
  exact w395855 A B hd _ s w244452

public theorem w634108 : w818212 := by
  intro K w512847 w691566 w361707 w262360 w831488 hL2 w791115 w395855 A B hd hr P hP
  rw [w492698]
  by_cases w513829 : w444119 A B ≤ (w703920 K : ℝ)
  · exact (w295253 w512847 w691566 w395855 hd w513829 hP).trans (le_max_right _ _)
  · exact (w582831 w512847 w361707 w262360 w831488 hL2 w791115 hd hr (not_le.mp w513829) hP).trans
      (le_max_left _ _)

end w387988
