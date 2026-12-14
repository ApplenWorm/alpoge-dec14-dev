import P.M37230

noncomputable section
namespace w439130.w000119
open NumberField Module w439130.v896959 w439130.F
open w357961.w560388.w574028 (ex)

namespace w681811

theorem w421693 (F : Type) [Field F] [NumberField F] : 1 ≤ w627752 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold w627752
  linarith

theorem w363723 (d q r : ℕ) :
    2 * (q + 1) * (d + q + 2) ≤ w316249 d q r ∧ d + w859182 d ≤ w316249 d q r ∧
      r ^ 4 * d ≤ w316249 d q r := by
  have h1 : 1 ≤ (q + 1) ^ 2 * (d + q + 2) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2 : 2 * (q + 1) * (d + q + 2) ≤ 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 := by
    have e : 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 =
        100 * ((q + 1) * (d + q + 2)) * ((q + 1) ^ 2 * (d + q + 2)) := by ring
    rw [e]
    nlinarith
  have h3 : 1 ≤ (r + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos r)
  have h4 : r ^ 4 ≤ (r + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ r) 4
  have h5 : d ≤ 100 * d * (r + 1) ^ 4 := by nlinarith
  have w911673 : r ^ 4 * d ≤ 100 * d * (r + 1) ^ 4 := by nlinarith
  unfold w316249
  exact ⟨h2.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    Nat.add_le_add_right (h5.trans (Nat.le_add_left _ _)) _,
    w911673.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))⟩

theorem w522362 {C m : ℕ} {L B h : ℝ} (hm : m ≤ C) (w821773 : 1 ≤ C) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hC : (C : ℝ) * (L + B) ≤ h) : B + m * L ≤ h := by
  have e1 : (m : ℝ) ≤ C := by exact_mod_cast hm
  have e2 : (1 : ℝ) ≤ C := by exact_mod_cast w821773
  nlinarith

theorem w052245 {n : ℤ} (hn : n ≠ 0) : v023688 n = Real.log |(n : ℝ)| := by
  have h : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  unfold v023688
  rw [max_eq_right h]

theorem w200685 (w928473 : w287648) {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (n : ℕ) :
    w168457 (x ^ n) ≤ n * w168457 x := by
  induction n with
  | zero =>
    have h := ((w928473 F 1 1).2.2.2.2.2.2.2 1).1
    simp only [Int.cast_one] at h
    simp [h, v023688]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [(w928473 F (x ^ n) x).1]

theorem w724260 {F : Type} [Field F] [NumberField F] {q r : ℕ} {B h : ℝ} (hB : 0 ≤ B)
    (hC : (w316249 (finrank ℚ F) q r : ℝ) * (w627752 F + B) ≤ h) :
    1 ≤ w627752 F ∧ w627752 F ≤ h ∧ 1 ≤ h ∧ B + 2 * (q + 1) * (finrank ℚ F + q + 2) * w627752 F ≤ h ∧ r * w627752 F ≤ h ∧
      (r : ℝ) ^ 4 * finrank ℚ F * w627752 F ≤ h ∧ finrank ℚ F * w627752 F + w859182 (finrank ℚ F) * w627752 F ≤ h := by
  have w110546 : 1 ≤ finrank ℚ F := Module.finrank_pos
  have w831488 : 1 ≤ w627752 F := w421693 F
  obtain ⟨hK1, hK2, w053404⟩ := w363723 (finrank ℚ F) q r
  have w163632 : 1 ≤ w316249 (finrank ℚ F) q r := le_trans (Nat.one_le_iff_ne_zero.mpr (by positivity)) hK1
  have key : ∀ m : ℕ, m ≤ w316249 (finrank ℚ F) q r → B + m * w627752 F ≤ h :=
    fun m hm => w522362 hm w163632 (by linarith) hB hC
  have h1 := key 1 w163632
  have h2 := key _ hK1
  have h3 := key r (le_trans (Nat.le_self_pow (by norm_num) r) (le_trans (Nat.le_mul_of_pos_right _ w110546) w053404))
  have h4 := key _ w053404
  have h5 := key _ hK2
  push_cast at h1 h2 h4 h5
  refine ⟨w831488, by linarith, by linarith, h2, by linarith, by linarith, by linarith⟩

theorem w950986 (w737560 : w096725) {F : Type} [Field F] [NumberField F] {q r : ℕ}
    {G : MvPolynomial (Fin 2) (𝓞 F)} {B : ℝ} {a b : 𝓞 F} {R : w826054 F r} (hB : 0 ≤ B) (hR : R.w767388 q G a b B)
    (hC : (w316249 (finrank ℚ F) q r : ℝ) * (w627752 F + B) ≤ w351061.ht ((a : F) / b)) :
    w168457 R.num ≤ 2 * w351061.ht ((a : F) / b) ∧ w168457 R.den ≤ 2 * w351061.ht ((a : F) / b) ∧
      w168457 (R.v080867 G) ≤ (2 * q + 1) * w351061.ht ((a : F) / b) := by
  set d : ℕ := finrank ℚ F with w760176
  set h : ℝ := w351061.ht ((a : F) / b) with w362091
  set L : ℝ := w627752 F with w298899
  obtain ⟨w831488, w998525, -, hk, -, -, -⟩ := w724260 hB hC
  have hnum : w168457 R.num ≤ 2 * h := by
    have h1 : w168457 R.num ≤ h + L + Real.log ((d : ℝ) + q + 1) := hR.w391816
    have h2 : Real.log ((d : ℝ) + q + 1) ≤ (d : ℝ) + q + 1 := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < d + q + 1)
      linarith
    have h3 : (d : ℝ) + q + 2 ≤ 2 * (q + 1) * (d + q + 2) := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ L)
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ d + q + 1) (sub_nonneg.mpr w831488)]
  have hden : w168457 R.den ≤ 2 * h := by
    have h1 : w168457 R.den ≤ h + L := hR.w269857
    linarith
  refine ⟨hnum, hden, ?_⟩
  have hB' : 0 ≤ B + q * Real.log (2 * ((d : ℝ) + q + 1)) + Real.log ((q : ℝ) + 1) := by
    have l1 : 0 ≤ Real.log (2 * ((d : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
    have w079641 : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
    have := mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) l1
    linarith
  have h0 := w737560 F q (R.v489398 G) _ R.num R.den hR.w475112 hB' hR.coeff
  have hmax : max (w168457 R.num) (w168457 R.den) ≤ 2 * h := max_le hnum hden
  have l1 : Real.log (2 * ((d : ℝ) + q + 1)) ≤ 2 * ((d : ℝ) + q + 1) := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * ((d : ℝ) + q + 1))
    linarith
  have w079641 : Real.log ((q : ℝ) + 1) ≤ q + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (q : ℝ) + 1)
    linarith
  have e1 := mul_le_mul_of_nonneg_left l1 (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  have e2 := mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  have w694113 : (q : ℝ) * (2 * ((d : ℝ) + q + 1)) + 2 * (q + 1) ≤ 2 * (q + 1) * (d + q + 2) := by nlinarith
  have w033666 : (2 * (q + 1) * (d + q + 2) : ℝ) ≤ 2 * (q + 1) * (d + q + 2) * L :=
    le_mul_of_one_le_right (by positivity) w831488
  show w168457 (w009707 (R.v489398 G) R.num R.den) ≤ _
  linarith

end w681811

open w681811 in
theorem w071334 : w681811 := by
  intro w737560 w928473 F _ _ q r K' G B a b R hq hr hB hR hC x
  set d : ℕ := finrank ℚ F with w760176
  set h : ℝ := w351061.ht ((a : F) / b) with w362091
  set L : ℝ := w627752 F with w298899
  have w110546 : 1 ≤ d := Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast w110546
  have w579870 : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have w255358 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨w831488, w998525, w420040, -, w975158, w279005, w792277⟩ := w724260 hB hC
  obtain ⟨hnum, hden, hV⟩ := w950986 w737560 hB hR hC
  have w767044 : 0 ≤ h := by linarith
  have w039650 : 0 ≤ (d : ℝ) * L := by positivity
  have w022212 : 0 ≤ (w859182 d : ℝ) * L := by positivity
  have w718289 : (d : ℝ) * L ≤ h := by linarith
  have w807921 : (r : ℝ) ^ 4 * L ≤ h := by
    have : (r : ℝ) ^ 4 * L ≤ (r : ℝ) ^ 4 * d * L := by
      have := mul_le_mul_of_nonneg_left hdR (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 4)
      nlinarith
    linarith
  have hV0 : 0 ≤ w168457 (R.v080867 G) := (w928473 F (R.v080867 G) 1).2.2.2.1
  have w595136 : 0 ≤ w370835 (R.v080867 G) := ((w928473 F (R.v080867 G) 1).2.2.2.2.2.1 hR.w582849).1
  have w788802 : w370835 (R.v080867 G) ≤ d * w168457 (R.v080867 G) := ((w928473 F (R.v080867 G) 1).2.2.2.2.2.1 hR.w582849).2
  have hr0 : (0 : ℝ) < r := by linarith
  have w528517 : w168457 R.beta ≤ (2 * q + 2) * h := by
    have h1 : w168457 R.beta ≤ (w168457 (R.v080867 G) - w370835 (R.v080867 G) / d) / r + d * L := hR.w663912
    have h2 : (w168457 (R.v080867 G) - w370835 (R.v080867 G) / d) / r ≤ w168457 (R.v080867 G) := by
      rw [div_le_iff₀ hr0]
      have : 0 ≤ w370835 (R.v080867 G) / d := div_nonneg w595136 (by positivity)
      nlinarith
    linarith
  have w359813 : w168457 (R.v080867 G * R.zeta ^ r) ≤ (2 * q + 2) * h := by
    have h1 : w168457 (R.v080867 G * R.zeta ^ r) ≤ w370835 (R.v080867 G) / d + r * L := hR.w241354
    have h2 : w370835 (R.v080867 G) / d ≤ w168457 (R.v080867 G) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have w759679 : R.beta ≠ 0 := by
    intro h0
    have e := hR.w305471
    rw [h0, mul_zero] at e
    exact hR.w257744.1 (Int.cast_eq_zero.mp e.symm)
  have w023143 : w168457 R.zeta ≤ (1 + ((d : ℝ) - 1) * (2 * q + 2)) * h := by
    have h1 := (w928473 F R.zeta R.beta).2.2.2.2.1 w759679
    rw [hR.w305471, ((w928473 F 0 0).2.2.2.2.2.2.2 _).1, w052245 hR.w257744.1] at h1
    have h2 : Real.log |(R.w379329 : ℝ)| ≤ d * L := hR.w812382
    have h3 := mul_le_mul_of_nonneg_left w528517 w579870
    linarith
  have hP : (∏ j, R.part j ^ ex r j) ≠ 0 := by
    intro h0
    have e := hR.split
    rw [h0, zero_mul] at e
    exact mul_ne_zero (Int.cast_ne_zero.mpr hR.w257744.2.1) hR.w582849 e
  have hPs : w168457 (∏ j, R.part j ^ ex r j) ≤ (2 * q + 2) * h := by
    have h1 : w168457 (∏ j, R.part j ^ ex r j) ≤ w168457 (R.v080867 G) + (r : ℝ) ^ 4 * L :=
      hR.w893332 _ (fun _ => le_rfl)
    linarith
  have w220781 : w168457 R.w433116 ≤ (d * (2 * q + 2)) * h := by
    have h1 := (w928473 F R.w433116 _).2.2.2.2.1 hP
    rw [show R.w433116 * ∏ j, R.part j ^ ex r j = R.w717333 * R.v080867 G by
      rw [mul_comm]; exact hR.split.symm] at h1
    have h2 := (w928473 F (R.w717333 : 𝓞 F) (R.v080867 G)).1
    rw [((w928473 F 0 0).2.2.2.2.2.2.2 _).1, w052245 hR.w257744.2.1] at h2
    have h3 : Real.log |(R.w717333 : ℝ)| ≤ (r : ℝ) ^ 4 * d * L := hR.w517859
    have h5 := mul_le_mul_of_nonneg_left hPs w579870
    linarith
  have w998640 : ∀ j, w168457 (R.part j) ≤ (2 * q + 2) * h := by
    intro j
    have hk : ∀ i, (Pi.single j 1 : Fin (r ^ 2 + 1) → ℕ) i ≤ ex r i := by
      intro i
      by_cases hij : i = j
      · subst hij
        simp only [Pi.single_eq_same, ex]
        split_ifs with hj0
        · omega
        · exact Nat.one_le_iff_ne_zero.mpr (fun e => hj0 (Fin.ext (by simp [e])))
      · simp [hij]
    have h1 := hR.w893332 _ hk
    have e : ∏ i, R.part i ^ (Pi.single j 1 : Fin (r ^ 2 + 1) → ℕ) i = R.part j := by
      simp [Pi.single_apply, pow_ite]
    rw [e] at h1
    linarith
  have hlead : w168457 (R.num ^ K' * R.w464261) ≤ (2 * K' + (2 * q + 2)) * h := by
    have h1 := (w928473 F (R.num ^ K') R.w464261).1
    have h2 := w200685 w928473 R.num K'
    have h3 := mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg K' : (0 : ℝ) ≤ K')
    have h4 : w168457 R.w464261 ≤ w168457 (R.v080867 G) + (r : ℝ) ^ 4 * L :=
      hR.w893332 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    linarith
  have w355310 : w168457 R.w073645 ≤ (2 * d + 1) * h := by
    have h1 : w168457 R.w073645 ≤ d * w168457 R.den + w859182 d * L := hR.w579351
    have h2 := mul_le_mul_of_nonneg_left hden (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    linarith
  have w689338 : w168457 R.w214677 ≤ (4 * d + 3) * h := by
    have e : R.w214677 * R.den = R.w627731 + -(R.w073645 * R.num) := by
      rw [← hR.w096180]
      ring
    have h1 := (w928473 F R.w214677 R.den).2.2.2.2.1 hR.w330723
    rw [e] at h1
    have h2 := (w928473 F (R.w627731 : 𝓞 F) (-(R.w073645 * R.num))).2.1
    rw [(w928473 F (R.w073645 * R.num) 0).2.2.1, ((w928473 F 0 0).2.2.2.2.2.2.2 _).1,
      w052245 hR.w257744.2.2.1] at h2
    have h3 := (w928473 F R.w073645 R.num).1
    have h4 : Real.log |(R.w627731 : ℝ)| ≤
        Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) + w859182 d * L := hR.w115058
    have h5 : Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) ≤ d * L := hR.w720017
    have hm0 : 0 ≤ w168457 (R.w073645 * R.num) := (w928473 F (R.w073645 * R.num) 1).2.2.2.1
    have w823810 : 0 ≤ Real.log |(R.w627731 : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs hR.w257744.2.2.1)
    have w911673 := max_le_add_of_nonneg w823810 hm0
    have h7 := mul_le_mul_of_nonneg_left hden w579870
    linarith
  have w877104 : 3 * (d : ℝ) ≤ d * q := by nlinarith
  have w146431 : (q : ℝ) ≤ d * q := by nlinarith
  have hK0 : (0 : ℝ) ≤ K' := Nat.cast_nonneg K'
  have bound : ∀ y : 𝓞 F, ∀ c : ℝ, w168457 y ≤ c * h → c ≤ 2 * K' + 9 * d * q →
      w168457 y ≤ (2 * K' + 9 * d * q) * h :=
    fun y c hy hc => hy.trans (mul_le_mul_of_nonneg_right hc w767044)
  rcases x with i | j
  · fin_cases i
    · exact bound _ _ hnum (by nlinarith only [w877104, w146431, hK0, w255358, hdR])
    · exact bound _ _ hden (by nlinarith only [w877104, w146431, hK0, w255358, hdR])
    · exact bound _ _ w528517 (by nlinarith only [w877104, w146431, hK0, w255358, hdR])
    · exact bound _ _ w359813 (by nlinarith only [w877104, w146431, hK0, w255358, hdR])
    · exact bound _ _ w023143 (by nlinarith only [w877104, w146431, hK0, w255358, hdR])
    · exact bound _ _ w220781 (by nlinarith only [w877104, w146431, hK0, w255358, hdR])
    · exact bound _ _ hlead (by nlinarith only [w877104, w146431, hK0, w255358, hdR])
    · exact bound _ _ w355310 (by nlinarith only [w877104, w146431, hK0, w255358, hdR])
    · exact bound _ _ w689338 (by nlinarith only [w877104, w146431, hK0, w255358, hdR])
  · exact bound _ _ (w998640 j) (by nlinarith only [w877104, w146431, hK0, w255358, hdR])

end w439130.w000119
