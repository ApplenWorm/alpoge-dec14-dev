module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace w920300.v307400.w815010

theorem w366461 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

theorem w868645 {k σ' Y w461455 w698149 w854903 w214124 NF o ε T M Θ c Pl lo hi ϖ q g w599178 Dg I I' r e₀ : ℝ}
    (hk : 3 ≤ k) (w602379 : k ≤ T) (hσ : 1 ≤ σ') (hT : 100 ≤ T) (w116903 : 0 ≤ o) (w122121 : o ≤ 1) (w167010 : o * T ^ 10 ≤ ε)
    (w597482 : 0 ≤ Y) (w861811 : Y ≤ w461455) (w705319 : w461455 ≤ T) (w966046 : 0 ≤ w698149) (w029736 : w698149 ≤ T) (w163873 : 0 ≤ w854903) (w540962 : w854903 ≤ w698149)
    (w496527 : 0 ≤ w214124) (w447909 : w214124 ≤ T)
    (w869464 : M = 0 ∨ (1 ≤ M ∧ 1 ≤ Θ)) (w694086 : w461455 ^ 2 ≤ 2 * M * Θ) (w989790 : 0 ≤ Pl) (hPl : Pl ≤ M)
    (hc : 200 ≤ c) (w845218 : 0 ≤ ϖ) (w206306 : 1 ≤ lo) (w475534 : lo ≤ hi) (w897294 : 4 * lo ≤ k * σ')
    (hq : q = √M * Θ * ϖ) (hg0 : 0 ≤ g) (w815993 : g ≤ o)
    (w751453 : 0 ≤ NF) (hNF : NF ≤ k * (σ' * w698149 + σ' * o + 4) + (lo * w214124 + lo * g + 4)) (hr0 : 0 ≤ r) (hr : r ≤ o)
    (w848723 : 0 ≤ e₀) (he₀ : e₀ ≤ 11 * o)
    (hI' : k * σ' * w599178 - Dg - 2 * Pl -
        ((((k + 1) * (σ' * o + 4 + lo * g) + k * σ' * o + lo * (q + o)) * w461455) +
          o * (k * (σ' * (w854903 + o)) + lo * (w214124 + q + o))) -
        r * Y - ((NF + Y) * e₀ + e₀ ^ 2 / 2) ≤ I')
    (hI : I' - (k * (3 * (σ' * o) + 10) + (3 * (lo * g) + 10)) * Y ≤ I) :
    k * σ' * w599178 - Dg - (c * Θ ^ 2 * (M * (hi * ϖ + k)) / 2 + k * σ' * ε) ≤ I := by
  have w532320 : 0 ≤ k := by linarith
  have w732630 : 0 ≤ σ' := by linarith
  have w917643 : 0 ≤ w461455 := w597482.trans w861811
  have w293437 : 1 ≤ k * σ' := one_le_mul_of_one_le_of_one_le (by linarith) hσ
  have w971163 : 0 ≤ lo := by linarith
  have hK0 : 0 ≤ k * σ' := by linarith
  have hU : 0 ≤ k * σ' * o := mul_nonneg hK0 w116903
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w492727 : Y ≤ T := w861811.trans w705319
  have w619423 : 2 * Pl + 14 * (k + 1) * w461455 + lo * q * w461455 + o * (lo * q) ≤
      c * Θ ^ 2 * (M * (hi * ϖ + k)) / 2 := by
    rcases w869464 with hM | ⟨hM, hΘ⟩
    · subst hM
      have hP : Pl = 0 := le_antisymm hPl w989790
      have hY : w461455 = 0 :=
        le_antisymm (w366461 w917643 le_rfl (by linarith [w694086])) w917643
      have hq' : q = 0 := by simp [hq]
      rw [hP, hY, hq']
      simp
    · have w646646 : 0 ≤ M := by linarith
      have w423507 : 0 ≤ Θ := by linarith
      have hs0 : 0 ≤ √M := Real.sqrt_nonneg _
      have hss : √M ^ 2 = M :=    Real.sq_sqrt w646646
      have w497691 : 1 ≤ √M := Real.one_le_sqrt.mpr hM
      have hs1 : √M ≤ M := by
        calc √M ≤ √M * √M := le_mul_of_one_le_right hs0 w497691
          _ = M := Real.mul_self_sqrt w646646
      have w155282 : Θ ≤ Θ ^ 2 := le_self_pow₀ hΘ (by norm_num)
      have w190203 : 0 ≤ q := by rw [hq]; exact mul_nonneg (mul_nonneg hs0 w423507) w845218
      have w918561 : 1 ≤ M * Θ := one_le_mul_of_one_le_of_one_le hM hΘ
      have w272520 : w461455 ≤ 2 * M * Θ := by
        rcases le_total w461455 1 with h | h
        · linarith
        · have : w461455 ≤ w461455 ^ 2 := le_self_pow₀ h (by norm_num)
          linarith
      have w890949 : q ≤ M * Θ ^  2 * ϖ := by
        have h1 : √M * Θ ≤ M *    Θ ^ 2 := mul_le_mul hs1 w155282 w423507 w646646
        rw [hq]
        exact mul_le_mul_of_nonneg_right h1 w845218
      have hV0 : 0 ≤ M * Θ ^ 2    * ϖ := by positivity
      have w009376 : q * w461455 ≤ 2 * (M * Θ ^ 2 * ϖ) := by
        have hsq : (q * w461455) ^ 2 ≤ (2 * (M * Θ ^ 2 * ϖ)) ^ 2 := by
          have e : (q * w461455) ^ 2 = M * Θ ^ 2 * ϖ ^ 2 * w461455 ^ 2 := by
            calc (q * w461455) ^ 2 = √M ^ 2 * Θ ^ 2 * ϖ ^ 2 * w461455 ^ 2 := by rw [hq]; ring
              _ = M * Θ ^ 2 *     ϖ ^ 2 * w461455 ^ 2 := by rw [hss]
          rw [e]
          have h1 : M * Θ ^ 2     * ϖ ^ 2 * w461455 ^ 2 ≤ M * Θ ^ 2 * ϖ ^ 2 * (2 * M * Θ) :=
            mul_le_mul_of_nonneg_left w694086 (by positivity)
          have w755122 : Θ ≤ 2 * Θ ^ 2 := by linarith
          have h2 := mul_le_mul_of_nonneg_left w755122 (by positivity : 0 ≤ 2 * (M ^ 2 * Θ ^ 2 * ϖ ^ 2))
          have e2 : M * Θ ^ 2     * ϖ ^ 2 * (2 * M * Θ) = 2 * (M ^ 2 * Θ ^ 2 * ϖ ^ 2) * Θ := by ring
          have w694113 : (2 * (M * Θ ^ 2 * ϖ)) ^ 2 = 2 * (M ^ 2 * Θ ^ 2 * ϖ ^ 2) * (2 * Θ ^ 2) := by ring
          rw [w694113]
          linarith
        exact w366461             (mul_nonneg w190203 w917643) (by linarith) hsq
      have w806686 : lo * q ≤ hi  * (M * Θ ^ 2 * ϖ) := mul_le_mul w475534 w890949 w190203 (by linarith)
      have w311401 : lo * (q *    w461455) ≤ hi * (2 * (M * Θ ^ 2 * ϖ)) :=
        mul_le_mul w475534 w009376 (mul_nonneg w190203 w917643) (by linarith)
      have w024174 : o * (lo * q) ≤ lo * q := mul_le_of_le_one_left (mul_nonneg w971163 w190203) w122121
      have w619636 : (k + 1) * w461455 ≤ (2 * k) * (2 * M * Θ) := mul_le_mul (by linarith) w272520 w917643 (by linarith)
      have w854880 : M * Θ ≤ M *  Θ ^ 2 := mul_le_mul_of_nonneg_left w155282 w646646
      have w568533 : k * (M * Θ)  ≤ k * (M * Θ ^ 2) := mul_le_mul_of_nonneg_left w854880 w532320
      have w547309 : 0 ≤ k * (M * Θ ^ 2) := by positivity
      have w226245 : M ≤ k * (M * Θ ^ 2) := by
        have h1 : M ≤ M * Θ ^     2 := le_mul_of_one_le_right w646646 (by linarith)
        have h2 : M * Θ ^ 2 ≤     k * (M * Θ ^ 2) := le_mul_of_one_le_left (by positivity) (by linarith)
        linarith
      have w673740 := mul_le_mul_of_nonneg_right hc w547309
      have w428575 : 0 ≤ hi * (M  * Θ ^ 2 * ϖ) := mul_nonneg (by linarith) hV0
      have w093242 := mul_le_mul_of_nonneg_right hc w428575
      have w911673 : c * Θ ^ 2 * (M * (hi * ϖ + k)) / 2 =
          c * (k * (M * Θ ^ 2))   / 2 + c * (hi * (M * Θ ^ 2 * ϖ)) / 2 := by ring
      have w586233 : lo * q * w461455 = lo * (q * w461455) := by ring
      rw [w911673, w586233]
      linarith
  have w524049 : lo ≤ k * σ' / 4 := by linarith
  have w384647 : lo * o ≤ k * σ' * o / 4 := by
    have := mul_le_mul_of_nonneg_right w524049 w116903
    linarith
  have hlg : lo * g ≤ k * σ' * o / 4 := le_trans (mul_le_mul_of_nonneg_left w815993 w971163) w384647
  have w337848 : 0 ≤ lo * g := mul_nonneg w971163 hg0
  have w578897 : k + 1 ≤ 2 * k := by linarith
  have w400495 : k + 1 ≤ 2 * T := by linarith
  have hA1 : (k + 1) * (σ' * o) ≤ 2 * (k * σ' * o) := by
    have := mul_le_mul_of_nonneg_right w578897 (mul_nonneg w732630 w116903)
    linarith
  have hA2 : (k + 1) * (lo * g) ≤ (2 * T) * (k * σ' * o / 4) := mul_le_mul w400495 hlg w337848 (by linarith)
  have hS1 : (k + 1) * (σ' * o + lo * g) * w461455 ≤ (2 * (k * σ' * o) + (2 * T) * (k * σ' * o / 4)) * T := by
    have h : (k + 1) * (σ' * o + lo * g) ≤ 2 * (k * σ' * o) + (2 * T) * (k * σ' * o / 4) := by
      have e : (k + 1) * (σ' * o + lo * g) = (k + 1) * (σ' * o) + (k + 1) * (lo * g) := by ring
      linarith
    exact mul_le_mul h w705319 w917643 (by positivity)
  have hS2 : k * σ' * o * w461455 ≤ k * σ' * o * T := mul_le_mul_of_nonneg_left w705319 hU
  have w578794 : lo * o * w461455 ≤ k * σ' * o / 4 * T := mul_le_mul w384647 w705319 w917643 (by positivity)
  have w845014 : k * σ' * o * (w854903 + o) ≤ k * σ' * o * (T + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hU
  have w889736 : lo * o * (w214124 + o) ≤ k * σ' * o / 4 * (T + 1) :=
    mul_le_mul w384647 (by linarith) (by linarith) (by positivity)
  have w965338 : o ≤ k * σ' * o := le_mul_of_one_le_left w116903 w293437
  have w383785 : r * Y ≤ k * σ' * o * T := by
    have h1 : r * Y ≤ o * T := mul_le_mul hr w492727 w597482 w116903
    have h2 : o * T ≤ k * σ' * o * T := mul_le_mul_of_nonneg_right w965338 (by linarith)
    linarith
  have w586322 : NF + Y ≤ k * σ' * (3 * T + 10) := by
    have h1 : k * σ' * w698149 ≤ k * σ' * T := mul_le_mul_of_nonneg_left w029736 hK0
    have h2 : k * σ' * o ≤ k * σ' := mul_le_of_le_one_right hK0 w122121
    have h3 : k ≤ k * σ' := le_mul_of_one_le_right w532320 hσ
    have h4 : lo * w214124 ≤ k * σ' / 4 * T := mul_le_mul w524049 w447909 w496527 (by positivity)
    have h5 : T ≤ k * σ' * T := le_mul_of_one_le_left (by linarith) w293437
    have e1 : k * (σ' * w698149 + σ' * o + 4) = k * σ' * w698149 + k * σ' * o + 4 * k := by ring
    linarith
  have w214926 : (NF + Y) * e₀ ≤ k * σ' * (3 * T + 10) * (11 * o) :=
    mul_le_mul w586322 he₀ w848723 (by positivity)
  have w115471 : e₀ ^ 2 / 2 ≤ 61 * (k * σ' * o) := by
    have h1 : e₀ ^ 2 ≤ (11 * o) ^ 2 := pow_le_pow_left₀ w848723 he₀ 2
    have h2 : (11 * o) ^ 2 ≤ 121 * o := by
      have h3 : o * o ≤ o := mul_le_of_le_one_left w116903 w122121
      have e : (11 * o) ^ 2 = 121 * (o * o) := by ring
      linarith
    linarith
  have w065510 : k * σ' * o * Y ≤ k * σ' * o * T := mul_le_mul_of_nonneg_left w492727 hU
  have w507826 : lo * g * Y ≤ k * σ' * o / 4 * T := mul_le_mul hlg w492727 w597482 (by positivity)
  have w729231 : (k + 1) * Y ≤ (k + 1) * w461455 := mul_le_mul_of_nonneg_left w861811 (by linarith)
  have w615683 : 43 * T + 173 ≤ T ^ 2 := by
    have h1 : 100 * T ≤ T * T := mul_le_mul_of_nonneg_right hT (by linarith)
    have e : T ^ 2 = T * T := by ring
    linarith
  have w795835 : (2 : ℝ) ≤ T ^ 8 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ w857782 (by norm_num)))
  have w957931 : 2 * T ^ 2 ≤ T ^ 10 := by
    calc 2 * T ^ 2 ≤ T ^ 8 * T ^ 2 := mul_le_mul_of_nonneg_right w795835 (sq_nonneg T)
      _ = T ^ 10 := by ring
  have w721042 := mul_le_mul_of_nonneg_left w615683 hU
  have w315701 := mul_le_mul_of_nonneg_left w957931 hU
  have w015004 : k * σ' * (o * T ^ 10) ≤ k * σ' * ε := mul_le_mul_of_nonneg_left w167010 hK0
  have hUT : 0 ≤ k * σ' * o * T := by positivity
  linarith [hI', hI, w619423, hS1, hS2, w578794, w845014, w889736, w383785, w214926, w115471, w065510, w507826, w729231, w721042, w315701, w015004]

end w920300.v307400.w815010
