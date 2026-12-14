module
public import P.M91130
public import P.M69944
public import P.M48164
public import P.M38826
public import P.M43044
public import P.M90802
public import P.M20950
public import P.M07908
public import P.M09968

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.w358651

open w883580 w357961 w357961.w080701 w903466 w920300.v599355

theorem w479166 {Θ : ℝ} (hΘ : 100 ≤ Θ) : Θ * (Θ + 2) ≤ Θ ^ 3 := by
  have h1 : Θ + 2 ≤ Θ ^ 2 := by nlinarith
  calc Θ * (Θ + 2) ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = Θ ^ 3 := by ring

theorem w946232 {Θ : ℝ} (hΘ : 100 ≤ Θ) (k : ℕ) : 40 * ((k : ℝ) + 20) * Θ ≤ Θ ^ (k + 3) := by
  have h1 : (1 : ℝ) + (k : ℝ) * 99 ≤ 100 ^ k := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 99 by norm_num) k
    norm_num at this ⊢
    linarith
  have h2 : (100 : ℝ) ^ k ≤ Θ ^ k := pow_le_pow_left₀ (by norm_num) hΘ k
  have h3 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have w423507 : 0 ≤ Θ := by linarith
  have hk : 40 * ((k : ℝ) + 20) ≤ 100 ^ k * 10000 := by linarith
  calc 40 * ((k : ℝ) + 20) * Θ ≤ (100 ^ k * 10000) * Θ := mul_le_mul_of_nonneg_right hk w423507
    _ ≤ (Θ ^ k * Θ ^ 2) * Θ := by gcongr
    _ = Θ ^ (k + 3) := by ring

theorem w413013 {Θ T : ℝ} (hΘ : 1 ≤ Θ) (w404670 : 0 < T) {k c : ℕ} (w860707 : 1000 * k ≤ c) (w236722 : Θ ^ c ≤ T) :
    Θ ^ k ≤ T ^ (1 / 1000 : ℝ) := by
  have h0 : (0 : ℝ) ≤ Θ ^ k := by positivity
  rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 w404670.le (by norm_num),
    show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
  exact le_trans (pow_le_pow_right₀ hΘ (by omega)) w236722

theorem w304573 {T T' Θ : ℝ} {e m : ℕ} (w404670 : 0 < T) (he : e * Real.log 2 ≤ 9 / 20 * T') (w394628 : (m : ℝ) ≤ Θ)
    (w154330 : Real.log T ≤ Θ) :
    Real.log ((2 ^ e : ℝ) * 3 ^ m * (m + 1) * T ^ 10) ≤ 9 / 20 * T' + 13 * Θ := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hm1.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  have w317100 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have hlm : Real.log ((m : ℝ) + 1) ≤ m := by
    have := Real.log_le_sub_one_of_pos hm1
    linarith
  have w423507 : 0 ≤ Θ := le_trans (Nat.cast_nonneg m) w394628
  have h3 : (m : ℝ) * Real.log 3 ≤ Θ * 2 := mul_le_mul w394628 w317100 (Real.log_nonneg (by norm_num)) w423507
  push_cast
  linarith

theorem w744294 {A B T' Θ : ℝ} {k : ℕ} (hA1 : 1 ≤ A) (hΘ : 100 ≤ Θ)
    (w826553 : Real.log A ≤ 9 / 20 * T' + 13 * Θ) (w837082 : Real.log B ≤ ((k : ℝ) + 1) * Θ)
    (w036682 : 40 * ((k : ℝ) + 20) * Θ ≤ T') :
    Real.log ⌈max A B⌉₊ ≤ T' / 2 := by
  have w423507 : 0 ≤ Θ := by linarith
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have w384567 : 0 ≤ (k : ℝ) * Θ := mul_nonneg w532320 w423507
  have w388882 : 1 ≤ max A B := hA1.trans (le_max_left _ _)
  have w437349 : Real.log (max A B) ≤ 9 / 20 * T' + ((k : ℝ) + 20) * Θ := by
    rcases le_total A B with hab | hab
    · rw [max_eq_right hab]
      nlinarith
    · rw [max_eq_left hab]
      nlinarith
  have w190203 : 0 < ⌈max A B⌉₊ := Nat.ceil_pos.mpr (lt_of_lt_of_le one_pos w388882)
  have w480655 : (0 : ℝ) < ⌈max A B⌉₊ := by exact_mod_cast w190203
  have h1 : (⌈max A B⌉₊ : ℝ) ≤ 2 * max A B := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ max A B by linarith)
    linarith
  have h2 := Real.log_le_log w480655 h1
  rw [Real.log_mul (by norm_num) (by linarith)] at h2
  have w203211 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  nlinarith

theorem w200852 (hH : w883580.w416668) : ∀ ce C : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : w883580.w178017) (sc : w816080) (h η ε Θ : ℝ) (m κ kl w202795 N R : ℕ),
    ∀ hS : w437033 ce C c B x sc h η ε Θ m κ kl w202795 N R,
    ∀ i₀ : ℕ, (i₀ : ℝ) * η ≤ C * Real.log Θ + 1 →
    ∀ e : ℕ, e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      w883580.w081091 sc.n (v359527.w501028 (w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795)
          fun i => if i ∈ w153456.w766293 η i₀ w202795 then m else 0)
        (v359527.w501028 (w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795)
          fun i => if i ∈ w153456.w766293 η i₀ w202795 then m else 0) ≤ sc.T ∧
      ∃ (q : ℕ) (_ : NeZero q), (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q ∧
        Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 ∧
        Nonempty (w.w514595 sc q (v359527.w501028 (w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795)
          fun i => if i ∈ w153456.w766293 η i₀ w202795 then m else 0)) := by
  intro ce C
  obtain ⟨cF, hF⟩ := w502244.w763012.w244194 hH ce
  obtain ⟨w930378, hD⟩ := v599355.w465816 0 (max cF C)
  refine ⟨max w930378 (1000 * (cF + 3) + 3000), fun c hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl w202795 N R hS i₀ hi₀ e he
  have w643909 : w930378 ≤ c := le_trans (le_max_left _ _) hc
  have w536415 : 1000 * (cF + 3) + 3000 ≤ c := le_trans (le_max_right _ _) hc
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w285456 : (100 : ℝ) ≤ Θ := hS.w076532
  have w650868 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) w285456
  have w423507 : (0 : ℝ) < Θ := lt_of_lt_of_le (by norm_num) w285456
  have w236722 : Θ ^ c ≤ sc.T := hS.w817031
  have hx : 1 ≤ x := by
    have h2 : 1 < ⌈x⌉₊ := lt_of_lt_of_le (by norm_num) (le_trans hS.w069231 hS.w370779.w804391)
    have := (Nat.lt_ceil.mp h2).le
    exact_mod_cast this
  have w379142 := v468098.v426013.w924820 hx w643909 hS.w370779
  have w992994 : Θ ^ w930378 ≤ sc.T := le_trans (pow_le_pow_right₀ w650868 w643909) w236722
  have w268732 : 0 ≤ Real.log Θ := Real.log_nonneg w650868
  have hi₀' : (i₀ : ℝ) * η ≤ ((max cF C : ℕ) : ℝ) * Real.log Θ + 1 := by
    refine hi₀.trans ?_
    have : (C : ℝ) ≤ ((max cF C : ℕ) : ℝ) := by exact_mod_cast le_max_right cF C
    have := mul_le_mul_of_nonneg_right this w268732
    linarith
  obtain ⟨w106278, w643445, w465659⟩ := hD ce B x sc h η Θ hS.hh hS.hη hS.w018422 i₀ w202795 w379142 (Nat.zero_le _) hS.w350050 w285456
    w992994 hS.w047749 hi₀' hS.w510850
  obtain ⟨hst, w782733, h1b, hsupp⟩ := w095227.w572085 hS.hh hS.hη hS.w018422 hS.w206267 i₀ w202795 hS.w510850
  have w195375 : (1 : ℝ) ≤ (w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795).β := (one_le_pow₀ w857782).trans w643445.2.2.1
  have w909999 : (w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795).β ≤ h := by
    show h * Real.exp (-((i₀ : ℝ) * η)) ≤ h
    exact mul_le_of_le_one_right hS.hh.le (Real.exp_le_one_iff.mpr (by
      have : 0 ≤ (i₀ : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hS.hη.le
      linarith))
  have w420040 : (1 : ℝ) ≤ h := w195375.trans w909999
  have w180309 : (7 : ℝ) ≤ sc.Y := by
    obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.w654244]; norm_num)
    have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.w899016 P hP
    exact h7.trans (sc.w694196 P hP).2
  have w597482 : (0 : ℝ) < sc.Y := lt_of_lt_of_le (by norm_num) w180309
  have w146394 : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le w597482]
    exact le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) w180309
  have w075696 : (sc.n : ℝ) ≤ Θ := by
    have := mul_le_mul_of_nonneg_left w146394 (Nat.cast_nonneg sc.n)
    linarith [hS.w551161]
  have w570767 : Real.log h ≤ Θ := by
    have w646872 : h ≤ h * sc.T := le_mul_of_one_le_right (by linarith) w857782
    exact (Real.log_le_log hS.hh w646872).trans hS.w198321
  have w154330 : Real.log sc.T ≤ Θ := by
    have w646872 : sc.T ≤ h * sc.T := le_mul_of_one_le_left w404670.le w420040
    exact (Real.log_le_log w404670 w646872).trans hS.w198321
  have w156420 : w883580.w081091 sc.n (v359527.w501028 (w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795) fun i => if i ∈ w153456.w766293 η i₀ w202795 then m else 0) (v359527.w501028 (w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795) fun i => if i ∈ w153456.w766293 η i₀ w202795 then m else 0) ≤ sc.T := by
    have w625366 : (1 : ℝ) ≤ 3 * h := by linarith
    refine (w883580.w957713 hst.1 h1b w625366 fun j μ w713276 =>
      ⟨lt_of_le_of_lt w195375 (hsupp j μ w713276).1, (hsupp j μ w713276).2⟩).trans ?_
    have w491648 : Real.log (3 * h) = Real.log 3 + Real.log h := Real.log_mul (by norm_num) hS.hh.ne'
    have w317100 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    have w308160 : 0 ≤ Real.log (3 * h) := Real.log_nonneg w625366
    calc (sc.n : ℝ) * Real.log (3 * h) ≤ Θ * (Θ + 2) := mul_le_mul w075696 (by rw [w491648]; linarith) w308160 w423507.le
      _ ≤ Θ ^ 3 := w479166 w285456
      _ ≤ Θ ^ c := pow_le_pow_right₀ w650868 (by omega)
      _ ≤ sc.T := w236722
  have w036682 : 40 * ((cF : ℝ) + 20) * Θ ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (w946232 w285456 cF).trans (w413013 w650868 w404670 (by omega) w236722)
  have w783926 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  obtain ⟨A, w948971⟩ : ∃ A : ℝ, A = (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 := ⟨_, rfl⟩
  obtain ⟨w413114, w332491⟩ : ∃ w413114 : ℝ, w413114 = sc.Y ^ sc.n * (h * sc.T) ^ cF := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    rw [w948971]
    have h1 : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h4 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
    have := mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (by norm_num) (by positivity)) h3 (by norm_num)
      (by positivity)) h4 (by norm_num) (by positivity)
    simpa using this
  have w394628 : (m : ℝ) ≤ Θ := hS.w937904
  have w826553 : Real.log A ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) + 13 * Θ := w948971 ▸ w304573 w404670 he w394628 w154330
  have w837082 : Real.log w413114 ≤ ((cF : ℝ) + 1) * Θ := by
    rw [w332491, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hS.w551161
    have h2 : (cF : ℝ) * Real.log (h * sc.T) ≤ cF * Θ := mul_le_mul_of_nonneg_left hS.w198321 (Nat.cast_nonneg _)
    linarith
  have w388882 : 1 ≤ max A w413114 := hA1.trans (le_max_left _ _)
  have w190203 : 0 < ⌈max A w413114⌉₊ := Nat.ceil_pos.mpr (lt_of_lt_of_le one_pos w388882)
  have w822185 : NeZero ⌈max A w413114⌉₊ := ⟨w190203.ne'⟩
  have w142431 : Real.log ⌈max A w413114⌉₊ ≤ sc.T ^ (1 / 1000 : ℝ) / 2 :=
    w744294 hA1 w285456 w826553 w837082 w036682
  refine ⟨w156420, ⌈max A w413114⌉₊, w822185, ?_, w142431, ?_⟩
  · rw [← w948971]
    exact (le_max_left _ _).trans (Nat.le_ceil _)
  · have w320978 : (1 : ℝ) ≤ (w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795).β * sc.T := by nlinarith
    have w909872 : ((w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795).β * sc.T) ^ cF ≤ sc.G :=
      (pow_le_pow_right₀ w320978 (le_max_left cF C)).trans w465659
    have w166180 : sc.Y ^ sc.n * ((w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795).β * sc.T) ^ cF ≤ ⌈max A w413114⌉₊ := by
      refine le_trans ?_ ((le_max_right A w413114).trans (Nat.le_ceil _))
      rw [w332491]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right w909999 w404670.le) cF) (by positivity)
    exact hF w sc (w539914 h η hS.hh hS.hη hS.w018422 i₀ w202795) (w883580.w481519.w451129   w643445 (le_max_left cF C))
      w909872 hS.w370779.w314360 w106278.1.2 _ _ hst w782733 h1b w166180
      (w142431.trans (le_trans (by linarith [Real.rpow_nonneg w404670.le (1 / 1000 : ℝ)])    w783926))

end w920300.Base.w358651
