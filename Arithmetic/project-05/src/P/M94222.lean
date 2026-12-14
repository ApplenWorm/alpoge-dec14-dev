module
public import P.M80389
public import P.M48449
public import Mathlib.Algebra.CubicDiscriminant

@[expose] public section

namespace w387988

open Real Polynomial w351061 NumberField

def w843974 (E X₀ : ℕ) : Prop :=
  ∀ x : ℝ, (X₀ : ℝ) ≤ x → ∀ m₁ m₂ m₃ : ℕ, x ≤ m₁ → m₁ < m₂ → m₂ < m₃ →
    (m₃ : ℝ) ≤ x + x ^ (1 / ((E : ℝ) + 1)) →
      ¬ (w707597 (m₁ : ℤ) ∧ w707597 (m₂ : ℤ) ∧ w707597 (m₃ : ℤ))

def w047948 (M : ℕ → ℕ → ℕ) : ℕ := 16 * M 3 3 + 15

def w909935 (M : ℕ → ℕ → ℕ) : ℕ := 2 ^ 16 * 3 ^ (8 * M 3 3)

private lemma w752389 {x y : ℤ} (hx : w707597 x) (hy : w707597 y) :
    w707597 (x * y) := by
  intro p hp hd
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h | h
  · exact (hx p hp h).mul_right y
  · exact (hy p hp h).mul_left x

private lemma w622466 (m : ℕ) : 1 ≤ w856042 m :=
  Finset.one_le_prod fun _ hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le

private lemma w962031 {x : ℤ} (hx0 : x ≠ 0) (hx : w707597 x) :
    w856042 x.natAbs ^ 2 ≤ x.natAbs := by
  have hn : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx0
  unfold w856042
  rw [← Finset.prod_pow]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_le_prod fun p hp => Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hd : (p : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
  have h2 : p ^ 2 ∣ x.natAbs := Int.natCast_dvd.mp (by exact_mod_cast hx p hpr hd)
  exact (hpr.pow_dvd_iff_le_factorization hn).mp h2

private noncomputable def w083530 (a b : ℤ) : ℤ[X] := (⟨1, a + b, a * b, 0⟩ : Cubic ℤ).toPoly

private lemma w814853 (a b : ℤ) : (w083530 a b).natDegree = 3 :=
  Cubic.natDegree_of_a_ne_zero one_ne_zero

private lemma w635511 (a b m : ℤ) : (w083530 a b).eval m = m * (m + a) * (m + b) := by
  simp [w083530, Cubic.toPoly]
  ring

private lemma w921166 (f : ℤ[X]) (m : ℤ) : w808530 f m 1 = f.eval m := by
  rw [w808530, eval_eq_sum_range]
  simp

private lemma w341900 {a b : ℤ} (ha : 0 < a) (hab : a < b) :
    ((w083530 a b).map (Int.castRingHom ℚ)).Separable := by
  have h : (w083530 a b).map (Int.castRingHom ℚ) =
      ∏ i : Fin 3, (X - C (![0, -(a : ℚ), -(b : ℚ)] i)) := by
    simp [w083530, Cubic.toPoly, Fin.prod_univ_three]
    ring
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hab' : (a : ℚ) < b := by exact_mod_cast hab
  rw [h, separable_prod_X_sub_C_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

private lemma w035097 {a b : ℤ} (ha : 0 < a) (hab : a < b) (i : ℕ) :
    |(w083530 a b).coeff i| ≤ 2 * b ^ 2 := by
  have hb1 : 1 ≤ b := by omega
  rcases i with _ | _ | _ | _ | i
  · rw [w083530, Cubic.coeff_eq_d]
    simp
    positivity
  · rw [w083530, Cubic.coeff_eq_c]
    dsimp only
    rw [abs_of_pos (mul_pos ha (by omega))]
    nlinarith
  · rw [w083530, Cubic.coeff_eq_b]
    dsimp only
    rw [abs_of_pos (by omega)]
    nlinarith
  · rw [w083530, Cubic.coeff_eq_a]
    simp
    nlinarith
  · rw [w083530, Cubic.coeff_eq_zero (by omega)]
    simp
    positivity

theorem w071513 {M : ℕ → ℕ → ℕ} (h : w086084 M) :
    w843974 (w047948 M) (w909935 M) := by
  intro x hx m₁ m₂ m₃ hx1 h12 h23 h3 ⟨p1, p2, w042049⟩
  set A : ℕ := M 3 3 with w948971
  have hE : ((w047948 M : ℕ) : ℝ) + 1 = 16 * ((A : ℝ) + 1) := by
    simp only [w047948, w948971]
    push_cast
    ring
  set η : ℝ := 1 / ((w047948 M : ℝ) + 1) with hη
  have w671926 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have w458178 : 0 < η := by rw [hη, hE]; positivity
  have w286216 : η * (16 * ((A : ℝ) + 1)) = 1 := by rw [hη, hE]; field_simp
  have w387727 : η ≤ 1 := by nlinarith
  have w273629 : (A : ℝ) * η ≤ 1 / 16 := by nlinarith
  have w203211 : 0 < log 2 := log_pos (by norm_num)
  have w657176 : log 2 ≤ log 3 := log_le_log (by norm_num) (by norm_num)
  have w966046 : 0 < w909935 M := by unfold w909935; positivity
  have hX1 : (1 : ℝ) ≤ w909935 M := by exact_mod_cast w966046
  have w345303 : log (w909935 M : ℝ) = 16 * log 2 + 8 * A * log 3 := by
    simp only [w909935, w948971]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, log_mul (by positivity) (by positivity), log_pow,
      log_pow]
    push_cast
    ring
  have hx0 : 0 < x := by linarith
  have w174577 : 1 ≤ x := by linarith
  set t : ℝ := (m₁ : ℝ) with ht
  have w038255 : 1 ≤ t := by linarith
  have hm₁ : 0 < m₁ := by exact_mod_cast (show (0 : ℝ) < m₁ by linarith)
  have w683721 : (m₁ : ℝ) < m₂ := by exact_mod_cast h12
  have w733159 : (m₂ : ℝ) < m₃ := by exact_mod_cast h23
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = x ^ η := ⟨_, rfl⟩
  have hy1 : 1 ≤ y := hy ▸ one_le_rpow w174577 w458178.le
  have hyx : y ≤ x := by
    have := rpow_le_rpow_of_exponent_le w174577 w387727
    rwa [rpow_one, ← hy] at this
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = (m₂ : ℤ) - m₁ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = (m₃ : ℤ) - m₁ := ⟨_, rfl⟩
  have ha0 : 0 < a := by omega
  have hab : a < b := by omega
  have hby : (b : ℝ) ≤ y := by
    rw [hb]
    push_cast
    linarith
  set H : ℕ := 2 * (m₃ - m₁) ^ 2 with w736681
  have w954584 : (H : ℤ) = 2 * b ^ 2 := by
    rw [w736681, hb]
    push_cast [Nat.cast_sub (show m₁ ≤ m₃ by omega)]
    ring
  have w775326 : 2 ≤ H := by rw [w736681]; nlinarith [show 1 ≤ m₃ - m₁ by omega]
  have w471291 : (H : ℝ) ≤ 2 * y ^ 2 := by
    have w790870 : (H : ℝ) = 2 * (b : ℝ) ^ 2 := by exact_mod_cast w954584
    have w055743 : (0 : ℝ) ≤ b := by exact_mod_cast (show (0 : ℤ) ≤ b by omega)
    rw [w790870]
    nlinarith
  have w152520 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hN : 1 * w808530 (w083530 a b) m₁ 1 = ((m₁ * m₂ * m₃ : ℕ) : ℤ) := by
    rw [one_mul, w921166, w635511, ha, hb]
    push_cast
    ring
  have w595136 : m₁ * m₂ * m₃ ≠ 0 := (Nat.mul_pos (Nat.mul_pos hm₁ (by omega)) (by omega)).ne'
  have key := h (w083530 a b) (w341900 ha0 hab) H 3 w775326
    (fun i => w954584 ▸ w035097 ha0 hab i) m₁ 1 isCoprime_one_right
    (by rw [hN]; exact_mod_cast w595136)
  rw [hN, Int.natAbs_natCast, w814853] at key
  have hmax : max |((m₁ : ℤ) : ℝ)| |((1 : ℤ) : ℝ)| = t := by
    simp only [Int.cast_natCast, Int.cast_one, abs_one]
    rw [abs_of_pos (by linarith), max_eq_left w038255]
  rw [hmax, show ((3 : ℕ) : ℝ) - 1 - 1 / ((3 : ℕ) + 1) = 7 / 4 by norm_num] at key
  set R : ℝ := (w856042 (m₁ * m₂ * m₃) : ℝ) with hR
  have hR1 : 1 ≤ R := by
    have := w622466 (m₁ * m₂ * m₃)
    rw [hR]
    exact_mod_cast this
  have w462571 : w707597 ((m₁ * m₂ * m₃ : ℕ) : ℤ) := by
    push_cast
    exact w752389 (w752389 p1 p2) w042049
  have hsq := w962031 (by exact_mod_cast w595136) w462571
  rw [Int.natAbs_natCast] at hsq
  have w227713 : R ^ 2 ≤ t * m₂ * m₃ := by
    rw [hR, ht]
    exact_mod_cast hsq
  have w881370 : (m₃ : ℝ) ≤ 2 * t := by linarith
  have w676891 : (m₂ : ℝ) * m₃ ≤ (2 * t) * (2 * t) :=
    mul_le_mul (by linarith) w881370 (by positivity) (by positivity)
  have w999325 : R ^ 2 ≤ 8 * t ^ 3 := by nlinarith
  set L := log t with hL
  have hxL : log x ≤ L := log_le_log hx0 hx1
  have w262360 : 16 * log 2 + 8 * A * log 3 ≤ L := by
    have := log_le_log (by positivity) hx
    rw [w345303] at this
    linarith
  have h1 : 7 / 4 * L ≤ A * log H + log R := by
    have := log_le_log (by positivity) key
    rwa [log_rpow (by linarith), log_mul (by positivity) (by positivity), log_pow] at this
  have h3 : log H ≤ log 2 + 2 * (η * log x) := by
    have := log_le_log w152520 w471291
    rwa [log_mul (by norm_num) (by positivity), log_pow, hy, log_rpow hx0] at this
  have h2 : A * log H ≤ A * (log 2 + 2 * (η * log x)) := mul_le_mul_of_nonneg_left h3 w671926
  have h5 : A * (η * log x) ≤ A * (η * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxL w458178.le) w671926
  have w911673 : 2 * log R ≤ log 8 + 3 * L := by
    have := log_le_log (by positivity) w999325
    rwa [log_pow, log_mul (by norm_num) (by positivity), log_pow] at this
  have w376869 : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
    norm_num
  have h7 : A * (η * L) ≤ L / 16 := by
    have := mul_le_mul_of_nonneg_right w273629 (show 0 ≤ L from log_nonneg w038255)
    linarith only [this]
  have w004267 : A * log 2 ≤ A * log 3 := mul_le_mul_of_nonneg_left w657176 w671926
  linarith only [h1, h2, h5, w911673, h7, w376869, w004267, w262360, w203211]

theorem w206558 {M M' : ℕ → ℕ → ℕ} (hMM' : ∀ q n, M q n ≤ M' q n) :
    w047948 M ≤ w047948 M' ∧
      w909935 M ≤ w909935 M' := by
  have h := hMM' 3 3
  refine ⟨by unfold w047948; omega, ?_⟩
  unfold w909935
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem w948038 {E X₀ : ℕ}
    (h : w843974 E X₀) : w288033 :=
  ⟨1 / ((E : ℝ) + 1), by positivity, X₀, h⟩

end w387988
