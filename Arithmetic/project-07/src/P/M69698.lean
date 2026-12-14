module
public import P.M65571
public import P.M73797

@[expose] public section

namespace w017667

open NumberField IsDedekindDomain Real Module w351061

variable {F : Type} [Field F] [NumberField F]

theorem w506691 {d : ℕ} {ε A : ℝ} (h : w588642 d ε A) (hd : finrank ℚ F = d) :
    w043280 F (1 + ε) (A * (1 + log |(discr F : ℝ)|)) :=
  fun x hx0 hx1 => h F hd x hx0 hx1

theorem w380713 {κ c : ℝ} (habc : w043280 F κ c) (hκ : 0 ≤ κ) {j : F} (hj0 : j ≠ 0)
    (hj1 : j ≠ 1728) {n M : ℕ} (w911673 : 6 ∣ n) (hn : n ≠ 0) (hM : 0 < M) {η : ℝ}
    (hE : w235342 (w967502 n j) + w235342 (w321388 n M j) ≤ η * (ht j + 1))
    (hθ : κ * (5 / 6 + 1 / M + η) < 1) :
    ht j ≤ (κ * (log n + η + 2 * log 1728) + c + log 1728) / (1 - κ * (5 / 6 + 1 / M + η)) := by
  set x : F := j / 1728 with w099048
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx0 : x ≠ 0 := div_ne_zero hj0 h1728
  have hx1 : x ≠ 1 := by
    intro h
    apply hj1
    rw [w099048, div_eq_one_iff_eq h1728] at h
    exact h
  have h1 := habc x hx0 hx1
  have h2 := w384136 hj0 hj1 w911673 hn hM
  have h3 : ht j ≤ ht x + log 1728 := by
    have := w195077 j (n := 1728) (by norm_num)
    simpa using this
  have w425588 : 0 < 1 - κ * (5 / 6 + 1 / M + η) := by linarith
  rw [le_div_iff₀ w425588]
  nlinarith [mul_le_mul_of_nonneg_left h2 hκ, mul_le_mul_of_nonneg_left hE hκ]

noncomputable def w346377 (κ : ℝ) : ℕ := ⌈36 * κ / (6 - 5 * κ)⌉₊ + 1

theorem w668116 {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ < 6 / 5) :
    0 < w346377 κ ∧
      κ * (5 / 6 + 1 / w346377 κ + 2 / w346377 κ) ≤ 1 - (6 - 5 * κ) / 12 := by
  have hpos : 0 < 6 - 5 * κ := by linarith
  have hM : 36 * κ / (6 - 5 * κ) < (w346377 κ : ℝ) := by
    unfold w346377
    push_cast
    linarith [Nat.le_ceil (36 * κ / (6 - 5 * κ))]
  have w931902 : (0 : ℝ) < w346377 κ :=
    lt_of_le_of_lt (div_nonneg (by linarith) hpos.le) hM
  refine ⟨by exact_mod_cast w931902, ?_⟩
  have hlt : 36 * κ < w346377 κ * (6 - 5 * κ) := by rwa [div_lt_iff₀ hpos] at hM
  have key : 3 * κ / w346377 κ < (6 - 5 * κ) / 12 := by
    rw [div_lt_div_iff₀ w931902 (by norm_num)]
    nlinarith
  have e : κ * (5 / 6 + 1 / (w346377 κ : ℝ) + 2 / w346377 κ) =
      5 * κ / 6 + 3 * κ / w346377 κ := by ring
  rw [e]
  linarith

end w017667
