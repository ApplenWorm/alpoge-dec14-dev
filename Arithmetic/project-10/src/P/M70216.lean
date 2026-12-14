module
public import P.M83014

namespace w387988

open WeierstrassCurve

private lemma w017604 {A B : ℤ} (h : w160820 A B ≠ 0) :
    (w923474 A B).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  have hΔ : (w923474 A B).Δ = -16 * (w160820 A B : ℚ) := by
    simp [w923474, w160820, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ]
  exact mul_ne_zero (by norm_num) (by exact_mod_cast h)

private lemma w609611 {A B : ℤ} (h : w160820 A B ≠ 0) {P : w131508 A B}
    (hP : IsOfFinAddOrder P) :
    addOrderOf P ≤ Nat.card (AddCommGroup.torsion (w131508 A B)) := by
  have := w017604 h
  have : Finite (AddCommGroup.torsion (w131508 A B)) := Affine.finite_torsion
  rw [← AddSubgroup.addOrderOf_mk P (show P ∈ AddCommGroup.torsion (w131508 A B) from hP)]
  exact addOrderOf_le_card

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

public theorem w555290 : w763623 := by
  intro w512847 w361707 w262360 w831488 hL2 w791115 w955936
  obtain ⟨w201609, hCf⟩ := w361707
  obtain ⟨w779472, hCs⟩ := w791115
  set c : ℕ := ⌈|w201609|⌉₊ with w215133
  set j : ℕ := 160 * c + 2 with w173466
  set n : ℕ := 4 ^ (j - 1) with w910356
  have hj1 : j - 1 = 160 * c + 1 := by omega
  have hnj : j * j ≤ n := by rw [w910356, hj1]; exact w854392 c
  set J₀ : ℝ := 20 * n * |w779472| with w449750
  set R : ℕ := ⌈Real.exp J₀⌉₊ with w758988
  let box : Finset (ℤ × ℤ) := Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R
  let f : ℤ × ℤ → ℕ := fun q => Nat.card (AddCommGroup.torsion (w131508 q.1 q.2))
  refine ⟨max ((58).factorial * (2 * 4 ^ j)) (box.sup f), ?_⟩
  intro A B hd hr P hP
  by_cases w513829 : w444119 A B ≤ J₀
  ·
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans (w609611 hd hP) ?_
    refine Finset.le_sup (f := f) (b := (A, B)) ?_
    have hmax : max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2 ≤ Real.exp J₀ := by
      rw [← Real.log_le_iff_le_exp (by positivity)]
      exact w513829
    have w924505 : Real.exp J₀ ≤ R := Nat.le_ceil _
    have w427030 : (|(A : ℝ)|) ≤ |(A : ℝ)| ^ 3 := by
      rcases eq_or_ne A 0 with h0 | h0
      · simp [h0]
      · have : (1 : ℝ) ≤ |(A : ℝ)| := by exact_mod_cast Int.one_le_abs h0
        exact le_self_pow₀ this (by norm_num)
    have w347809 : |(B : ℝ)| ≤ (B : ℝ) ^ 2 := by
      have := Int.le_self_sq (|B|)
      rw [sq_abs] at this
      exact_mod_cast this
    have w180920 : |A| ≤ (R : ℤ) := by
      have : |(A : ℝ)| ≤ ((R : ℤ) : ℝ) := by
        push_cast
        linarith [le_max_left ((|(A : ℝ)|) ^ 3) ((B : ℝ) ^ 2),
          le_max_left (max ((|(A : ℝ)|) ^ 3) ((B : ℝ) ^ 2)) 2]
      exact_mod_cast this
    have w885552 : |B| ≤ (R : ℤ) := by
      have : |(B : ℝ)| ≤ ((R : ℤ) : ℝ) := by
        push_cast
        linarith [le_max_right ((|(A : ℝ)|) ^ 3) ((B : ℝ) ^ 2),
          le_max_left (max ((|(A : ℝ)|) ^ 3) ((B : ℝ) ^ 2)) 2]
      exact_mod_cast this
    simp only [box, Finset.mem_product, Finset.mem_Icc]
    exact ⟨abs_le.mp w180920, abs_le.mp w885552⟩
  ·
    replace w513829 := not_le.mp w513829
    refine le_trans ?_ (le_max_left _ _)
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
      have w291681 := hCf A B hd j (by omega) w715738 w713276 hinj (w284169 A B) hT
      have w579418 : ∑ b, w633609 (w715738 b) = 0 :=
        Finset.sum_eq_zero fun b _ => (w512847 A B hd (w715738 b)).2 hQ.nsmul
      rw [w579418, mul_zero, zero_add] at w291681
      have h4 : (4 : ℝ) ^ j = 4 * (n : ℝ) := by
        rw [w910356]
        push_cast
        rw [← pow_succ', show j - 1 + 1 = j by omega]
      have w110434 : (4 : ℝ) ^ (j - 1) = (n : ℝ) := by rw [w910356]; push_cast; rfl
      rw [h4, w110434] at w291681
      have w815254 : 160 * c * j + 2 ≤ n := le_trans (w917658 c) hnj
      have w271105 : 160 * (c : ℝ) * (j : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast w815254
      have w755623 : w201609 ≤ (c : ℝ) := (le_abs_self w201609).trans (Nat.le_ceil _)
      have w632629 : 0 ≤ w444119 A B :=
        Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
      have := w144711 w271105 (Nat.cast_nonneg c) (Nat.cast_nonneg j) w632629 w755623
        (hCs A B hd hr) w291681
      linarith
    have hdvd : addOrderOf P ∣ (58).factorial * addOrderOf Q := by
      apply addOrderOf_dvd_of_nsmul_eq_zero
      rw [mul_comm, ← smul_smul, ← w282223, addOrderOf_nsmul_eq_zero]
    exact (Nat.le_of_dvd (by positivity) hdvd).trans (Nat.mul_le_mul_left _ w411500)

end w387988
