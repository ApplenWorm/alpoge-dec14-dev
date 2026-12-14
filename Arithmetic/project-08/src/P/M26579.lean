module
public import P.M61855

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

namespace w660059

section Cases

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
  {w : HeightOneSpectrum (𝓞 L)} {W : WeierstrassCurve F} {p : ℕ}

omit [Algebra F L] in
private lemma w781217 {a b : L} (ha : w.valuation L a ≤ 1) (hb : w.valuation L b ≤ 1)
    (h : w.valuation L (a * b) < 1) : w.valuation L a < 1 ∨ w.valuation L b < 1 := by
  by_contra hc
  simp only [not_or, not_lt] at hc
  have e1 := le_antisymm ha hc.1
  have e2 := le_antisymm hb hc.2
  rw [map_mul, e1, e2, one_mul] at h
  exact lt_irrefl _ h

omit [Algebra F L] in
private lemma w503970 {a b c r s : L} (h1 : w.valuation L (c - r * a) < w.valuation L b)
    (h2 : w.valuation L (r - s) < 1) (ha : w.valuation L a ≤ w.valuation L b)
    (hb : w.valuation L b ≠ 0) : w.valuation L (c - s * a) < w.valuation L b := by
  have e : c - s * a = (c - r * a) + (r - s) * a := by ring
  rw [e]
  refine Valuation.map_add_lt _ h1 ?_
  rw [map_mul]
  calc w.valuation L (r - s) * w.valuation L a
        ≤ w.valuation L (r - s) * w.valuation L b := mul_le_mul' le_rfl ha
    _ < 1 * w.valuation L b := mul_lt_mul_of_pos_right h2 (zero_lt_iff.2 hb)
    _ = w.valuation L b := one_mul _

private lemma w015212 {σ : L ≃ₐ[F] L} (hσ : w908950 w σ) {z r : L}
    (hz : w.valuation L z ≤ 1) (hr : σ z = r * z) : w.valuation L (z * (r - 1)) < 1 := by
  have := hσ z hz
  rwa [hr, show r * z - z = z * (r - 1) by ring] at this

omit [Algebra F L] in
private lemma w154829 {u a : L} (hu : w.valuation L u = 1)
    (h : w.valuation L (u * a) < 1) : w.valuation L a < 1 := by
  rwa [map_mul, hu, one_mul] at h

omit [Algebra F L] in
private lemma w695962 {a b : L} (ha : w.valuation L a ≤ 1) (hb : w.valuation L b ≤ 1) :
    w.valuation L (a - b) ≤ 1 ∧ w.valuation L (a + b) ≤ 1 :=
  ⟨le_trans (Valuation.map_sub _ _ _) (max_le ha hb),
    le_trans (Valuation.map_add _ _ _) (max_le ha hb)⟩

private lemma w760207 (hI : w358920) (w513829 : w553833)
    (hG : w652785 w (W.baseChange L) p) {σ : L ≃ₐ[F] L} (hσ : w908950 w σ)
    (P₀ : (W.baseChange L).toAffine.Point) (hP₀ : p • P₀ = 0) (w634209 : P₀ ≠ 0)
    (w640087 : w.valuation L (w987397 _ P₀) ^ 6 = w.valuation L (W.baseChange L).Δ)
    (S : (W.baseChange L).toAffine.Point) (hS : p • S = 0) (w268958 : (w063193 W σ S).xRep ≠ S.xRep)
    (h1 : w.valuation L (w987397 _ (w063193 W σ P₀) / w987397 _ P₀ - 1) < 1)
    (hχ : w.valuation L (w284548 _ (w063193 W σ P₀) / w284548 _ P₀ - 1) < 1 ∨
      w.valuation L (w284548 _ (w063193 W σ P₀) / w284548 _ P₀ + 1) < 1) : False := by
  have w647932 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hG.hΔ
  have hS0 : S ≠ 0 := by rintro rfl; exact w268958 (by rw [map_zero])
  have w308803 : w063193 W σ S ≠ 0 := w416823 W σ hS0
  have w413779 : p • w063193 W σ S = 0 := by rw [← map_nsmul, hS, map_zero]
  have w896554 := w838017 hI w513829 hG P₀ hP₀ w634209
  have w218222 : w.valuation L (w987397 _ P₀) ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at w640087; exact w647932 w640087.symm
  have w458178 : w.valuation L (w284548 _ P₀) ≠ 0 := by
    intro h; rw [h, zero_pow (by norm_num)] at w896554; exact w647932 w896554.symm
  have w913887 : w.valuation L (w987397 _ S) ≤ w.valuation L (w987397 _ P₀) :=
    le_of_pow_le_pow_left₀ (n := 6) (by norm_num) zero_le
      (by rw [w640087]; exact (w388860 hI hG S hS).1)
  have w956776 : w.valuation L (w284548 _ S) ≤ w.valuation L (w284548 _ P₀) :=
    le_of_pow_le_pow_left₀ (n := 4) (by norm_num) zero_le
      (by rw [w896554]; exact (w388860 hI hG S hS).2)
  have hX := w503970 (w486083 hI hG hσ P₀ w640087 S hS) h1 w913887 w218222
  rw [one_mul] at hX
  have w713293 : w.valuation L (w987397 _ (w063193 W σ S) - w987397 _ S) ^ 6 <
      w.valuation L (W.baseChange L).Δ := by
    rw [← w640087]; exact pow_lt_pow_left₀ hX zero_le (by norm_num)
  rcases hχ with hc | hc
  · have hY := w503970 (w899252 hI w513829 hG hσ P₀ hP₀ w634209 S hS) hc w956776 w458178
    rw [one_mul] at hY
    have w675721 : w.valuation L (w284548 _ (w063193 W σ S) - w284548 _ S) ^ 4 <
        w.valuation L (W.baseChange L).Δ := by
      rw [← w896554]; exact pow_lt_pow_left₀ hY zero_le (by norm_num)
    exact w268958 (by rw [w058163 w513829 hG _ _ w413779 hS w308803 hS0 w713293 w675721])
  · have hY := w503970 (s := -1) (w899252 hI w513829 hG hσ P₀ hP₀ w634209 S hS)
      (by rwa [sub_neg_eq_add]) w956776 w458178
    have e : w284548 _ (w063193 W σ S) - (-1) * w284548 _ S =
        w284548 _ (w063193 W σ S) - w284548 _ (-S) := by
      rw [(w684420 _ S).2]; ring
    rw [e] at hY
    have w675721 : w.valuation L (w284548 _ (w063193 W σ S) - w284548 _ (-S)) ^ 4 <
        w.valuation L (W.baseChange L).Δ := by
      rw [← w896554]; exact pow_lt_pow_left₀ hY zero_le (by norm_num)
    have w567820 : w.valuation L (w987397 _ (w063193 W σ S) - w987397 _ (-S)) ^ 6 <
        w.valuation L (W.baseChange L).Δ := by rw [(w684420 _ S).1]; exact w713293
    have := w058163 w513829 hG _ _ w413779 (by rw [smul_neg, hS, neg_zero]) w308803
      (neg_ne_zero.2 hS0) w567820 w675721
    exact w268958 (by rw [this, Affine.Point.xRep_neg])

end Cases

section w760667

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
  {w : HeightOneSpectrum (𝓞 L)} {W : WeierstrassCurve F} {p : ℕ}

private lemma w057165 (hG : w652785 w (W.baseChange L) p) {σ : L ≃ₐ[F] L}
    (hσ : w908950 w σ) {w545084 η α χ : L} (w218222 : w545084 ≠ 0) (w458178 : η ≠ 0)
    (w640087 : w.valuation L w545084 ^ 6 = w.valuation L (W.baseChange L).Δ)
    (w896554 : w.valuation L η ^ 4 = w.valuation L (W.baseChange L).Δ)
    (w786965 : σ w545084 = α * w545084) (w079547 : σ η = χ * η)
    (w527694 : w.valuation L (α - 1) < 1 →
      (w.valuation L (χ - 1) < 1 ∨ w.valuation L (χ + 1) < 1) → False)
    (ξ : L) (hξ : IsPrimitiveRoot ξ 12) :
    (w.valuation L (α + 1) < 1 ∧ w.valuation L (χ ^ 2 + 1) < 1 ∧
      w.valuation L (W.baseChange L).c₄ ^ 3 = w.valuation L (W.baseChange L).Δ ∧
      w.valuation L (w420111 (W.baseChange L) - 1728) < 1) ∨
    (∃ θ : L, θ ^ 2 + θ + 1 = 0 ∧ w.valuation L (α - θ) < 1 ∧
      (w.valuation L (χ - 1) < 1 ∨ w.valuation L (χ + 1) < 1) ∧
      w.valuation L (W.baseChange L).c₆ ^ 2 = w.valuation L (W.baseChange L).Δ ∧
      w.valuation L (w420111 (W.baseChange L)) < 1) := by
  obtain ⟨-, -, -, w148024, w833170, -⟩ := w746825 W σ
  set E := W.baseChange L with hE
  have hΔ := hG.hΔ
  have w647932 : w.valuation L E.Δ ≠ 0 := by simpa using hΔ
  have w546993 : w.valuation L w545084 ≠ 0 := by simpa using w218222
  have w823428 : w.valuation L η ≠ 0 := by simpa using w458178
  obtain ⟨h2, h3, -⟩ := w419376 w p hG.w911673
  have w215613 : w.valuation L (σ w545084) = w.valuation L w545084 :=
    (pow_left_inj₀ zero_le zero_le (n := 6) (by norm_num)).1
      (by rw [w640087]; exact w162022 W hσ hΔ w640087)
  have w814217 : w.valuation L (σ η) = w.valuation L η :=
    (pow_left_inj₀ zero_le zero_le (n := 4) (by norm_num)).1
      (by rw [w896554]; exact w162022 W hσ hΔ w896554)
  have w029613 : w.valuation L α = 1 := by
    rw [w786965, map_mul] at w215613
    calc w.valuation L α = w.valuation L α * w.valuation L w545084 / w.valuation L w545084 := by
          rw [mul_div_assoc, div_self w546993, mul_one]
      _ = 1 := by rw [w215613, div_self w546993]
  have w094524 : w.valuation L χ = 1 := by
    rw [w079547, map_mul] at w814217
    calc w.valuation L χ = w.valuation L χ * w.valuation L η / w.valuation L η := by
          rw [mul_div_assoc, div_self w823428, mul_one]
      _ = 1 := by rw [w814217, div_self w823428]
  have w549795 : χ ≠ 0 := by intro h; rw [h, map_zero] at w094524; exact zero_ne_one w094524
  have w863580 : w.valuation L (χ ^ 2) = 1 := by rw [map_pow, w094524, one_pow]
  have w191725 : w.valuation L (1728 : L) = 1 := by
    rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3]
    simp
  have w057364 : w.valuation L (w545084 ^ 3 / η ^ 2) = 1 := by
    have : w.valuation L w545084 ^ 3 = w.valuation L η ^ 2 :=
      (pow_left_inj₀ zero_le zero_le (n := 2) (by norm_num)).1
        (by rw [← pow_mul, ← pow_mul]; norm_num; rw [w640087, w896554])
    rw [map_div₀, map_pow, map_pow, this, div_self (pow_ne_zero _ w823428)]
  have hrel : E.c₄ ^ 3 / E.Δ - E.c₆ ^ 2 / E.Δ = 1728 := by
    rw [div_sub_div_same, ← E.c_relation, mul_div_assoc, div_self hΔ, mul_one]
  have w087302 : w.valuation L (E.c₄ ^ 3 / E.Δ) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ hG.hc zero_le
  have w118537 : w.valuation L (E.c₆ ^ 2 / E.Δ) ≤ 1 := by
    have e : E.c₆ ^ 2 / E.Δ = E.c₄ ^ 3 / E.Δ - 1728 := by rw [← hrel]; ring
    rw [e]; exact (w695962 w087302 w191725.le).1
  have hunit : w.valuation L (E.Δ / η ^ 4) = 1 := by
    rw [map_div₀, map_pow, w896554, div_self w647932]
  have w190810 : w.valuation L (E.c₄ * w545084 / η ^ 2) ^ 3 = w.valuation L (E.c₄ ^ 3 / E.Δ) := by
    rw [← map_pow, show (E.c₄ * w545084 / η ^ 2) ^ 3 =
        E.c₄ ^ 3 / E.Δ * (E.Δ / η ^ 4) * (w545084 ^ 3 / η ^ 2) by field_simp,
      map_mul, map_mul, w057364, hunit, mul_one, mul_one]
  have w058356 : w.valuation L (E.c₆ / η ^ 2) ^ 2 = w.valuation L (E.c₆ ^ 2 / E.Δ) := by
    rw [← map_pow, show (E.c₆ / η ^ 2) ^ 2 = E.c₆ ^ 2 / E.Δ * (E.Δ / η ^ 4) by field_simp,
      map_mul, hunit, mul_one]
  have w933774 : w.valuation L (E.c₄ * w545084 / η ^ 2) ≤ 1 :=
    le_of_pow_le_pow_left₀ (n := 3) (by norm_num) zero_le (by rw [w190810, one_pow]; exact w087302)
  have w064851 : w.valuation L (E.c₆ / η ^ 2) ≤ 1 :=
    le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le (by rw [w058356, one_pow]; exact w118537)
  have w773225 : w.valuation L (α ^ 3 - χ ^ 2) < 1 := by
    have hr : σ (w545084 ^ 3 / η ^ 2) = α ^ 3 / χ ^ 2 * (w545084 ^ 3 / η ^ 2) := by
      rw [map_div₀, map_pow, map_pow, w786965, w079547]; field_simp
    have := w154829 w057364 (w015212 hσ w057364.le hr)
    rw [show α ^ 3 - χ ^ 2 = χ ^ 2 * (α ^ 3 / χ ^ 2 - 1) by field_simp, map_mul, w863580, one_mul]
    exact this
  have hb : w.valuation L (E.c₆ / η ^ 2 * (1 - χ ^ 2)) < 1 := by
    have hr : σ (E.c₆ / η ^ 2) = 1 / χ ^ 2 * (E.c₆ / η ^ 2) := by
      rw [map_div₀, map_pow, w079547, w833170]; field_simp
    have := w015212 hσ w064851 hr
    rw [show E.c₆ / η ^ 2 * (1 - χ ^ 2) = χ ^ 2 * (E.c₆ / η ^ 2 * (1 / χ ^ 2 - 1)) by
      field_simp, map_mul, w863580, one_mul]
    exact this
  have hc : w.valuation L (E.c₄ * w545084 / η ^ 2 * (α - χ ^ 2)) < 1 := by
    have hr : σ (E.c₄ * w545084 / η ^ 2) = α / χ ^ 2 * (E.c₄ * w545084 / η ^ 2) := by
      rw [map_div₀, map_mul, map_pow, w786965, w079547, w148024]; field_simp
    have := w015212 hσ w933774 hr
    rw [show E.c₄ * w545084 / η ^ 2 * (α - χ ^ 2) =
        χ ^ 2 * (E.c₄ * w545084 / η ^ 2 * (α / χ ^ 2 - 1)) by field_simp, map_mul, w863580, one_mul]
    exact this
  have w593687 := w695962 w029613.le (le_of_eq (map_one _))
  have w864783 := w695962 w094524.le (le_of_eq (map_one _))
  have w882727 : w420111 E = E.c₄ ^ 3 / E.Δ := rfl
  rcases lt_or_eq_of_le w118537 with hK | hK
  · have hJ1 : w.valuation L (E.c₄ ^ 3 / E.Δ) = 1 := by
      refine le_antisymm w087302 (not_lt.1 fun w513829 => ?_)
      have := Valuation.map_sub_lt _ w513829 hK
      rw [hrel, w191725] at this
      exact lt_irrefl _ this
    have w359052 : w.valuation L (E.c₄ * w545084 / η ^ 2) = 1 :=
      (pow_left_inj₀ zero_le zero_le (n := 3) (by norm_num)).1 (by rw [w190810, hJ1, one_pow])
    have hc' := w154829 w359052 hc
    have w572075 : w.valuation L (α * ((α - 1) * (α + 1))) < 1 := by
      rw [show α * ((α - 1) * (α + 1)) = (α ^ 3 - χ ^ 2) - (α - χ ^ 2) by ring]
      exact Valuation.map_sub_lt _ w773225 hc'
    have w221939 : w.valuation L (χ ^ 2 - α) < 1 := by rwa [Valuation.map_sub_swap]
    rcases w781217 w593687.1 w593687.2 (w154829 w029613 w572075) with hm | hp1
    · exfalso
      refine w527694 hm (w781217 w864783.1 w864783.2 ?_)
      rw [show (χ - 1) * (χ + 1) = (χ ^ 2 - α) + (α - 1) by ring]
      exact Valuation.map_add_lt _ w221939 hm
    · left
      refine ⟨hp1, ?_, ?_, ?_⟩
      · rw [show χ ^ 2 + 1 = (χ ^ 2 - α) + (α + 1) by ring]
        exact Valuation.map_add_lt _ w221939 hp1
      · rw [map_div₀, map_pow, div_eq_one_iff_eq w647932] at hJ1; exact hJ1
      · rw [w882727, show E.c₄ ^ 3 / E.Δ - 1728 = E.c₆ ^ 2 / E.Δ by rw [← hrel]; ring]
        exact hK
  · have w397193 : w.valuation L (E.c₆ / η ^ 2) = 1 :=
      (pow_left_inj₀ zero_le zero_le (n := 2) (by norm_num)).1 (by rw [w058356, hK, one_pow])
    have hb' := w154829 w397193 hb
    have w731263 : w.valuation L (χ - 1) < 1 ∨ w.valuation L (χ + 1) < 1 := by
      refine w781217 w864783.1 w864783.2 ?_
      rw [show (χ - 1) * (χ + 1) = -(1 - χ ^ 2) by ring, Valuation.map_neg]
      exact hb'
    have hα1 : ¬ w.valuation L (α - 1) < 1 := fun h => w527694 h w731263
    have w831645 : w.valuation L (E.c₄ ^ 3 / E.Δ) < 1 := by
      refine lt_of_le_of_ne w087302 fun hJ1 => hα1 ?_
      have w359052 : w.valuation L (E.c₄ * w545084 / η ^ 2) = 1 :=
        (pow_left_inj₀ zero_le zero_le (n := 3) (by norm_num)).1 (by rw [w190810, hJ1, one_pow])
      have hc' := w154829 w359052 hc
      rw [show α - 1 = (α - χ ^ 2) - (1 - χ ^ 2) by ring]
      exact Valuation.map_sub_lt _ hc' hb'
    have w433219 : w.valuation L (α - 1) = 1 := le_antisymm w593687.1 (not_lt.1 hα1)
    have h31 : w.valuation L ((α - 1) * (α ^ 2 + α + 1)) < 1 := by
      rw [show (α - 1) * (α ^ 2 + α + 1) = (α ^ 3 - χ ^ 2) - (1 - χ ^ 2) by ring]
      exact Valuation.map_sub_lt _ w773225 hb'
    have hq := w154829 w433219 h31
    set θ₁ := ξ ^ 4 with hθ₁
    have w311785 : θ₁ ^ 3 = 1 := by rw [hθ₁, ← pow_mul]; exact hξ.pow_eq_one
    have w592488 : θ₁ ≠ 1 := hξ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have hθ : θ₁ ^ 2 + θ₁ + 1 = 0 := by
      have : (θ₁ - 1) * (θ₁ ^ 2 + θ₁ + 1) = 0 := by rw [← sub_eq_zero.2 w311785]; ring
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 w592488)
    have w402597 : w.valuation L θ₁ = 1 :=
      (pow_left_inj₀ zero_le zero_le (n := 3) (by norm_num)).1
        (by rw [← map_pow, w311785, map_one, one_pow])
    have w847923 : w.valuation L (θ₁ ^ 2) = 1 := by rw [map_pow, w402597, one_pow]
    have hf : w.valuation L ((α - θ₁) * (α - θ₁ ^ 2)) < 1 := by
      rw [show (α - θ₁) * (α - θ₁ ^ 2) = α ^ 2 + α + 1 + (θ₁ - 1 - α) * (θ₁ ^ 2 + θ₁ + 1) by
        ring, hθ, mul_zero, add_zero]
      exact hq
    have hJ' : w.valuation L (w420111 E) < 1 := by rw [w882727]; exact w831645
    have hK' : w.valuation L E.c₆ ^ 2 = w.valuation L E.Δ := by
      rw [map_div₀, map_pow, div_eq_one_iff_eq w647932] at hK; exact hK
    right
    rcases w781217 (w695962 w029613.le w402597.le).1 (w695962 w029613.le w847923.le).1 hf with
      h | h
    · exact ⟨θ₁, hθ, h, w731263, hK', hJ'⟩
    · exact ⟨θ₁ ^ 2, by linear_combination (θ₁ ^ 2 - θ₁ + 1) * hθ, h, w731263, hK', hJ'⟩

lemma w791451 (hI : w358920) (w513829 : w553833)
    (hG : w652785 w (W.baseChange L) p) {σ : L ≃ₐ[F] L} (hσ : w908950 w σ)
    (P₀ : (W.baseChange L).toAffine.Point) (hP₀ : p • P₀ = 0) (w634209 : P₀ ≠ 0)
    (w640087 : w.valuation L (w987397 _ P₀) ^ 6 = w.valuation L (W.baseChange L).Δ)
    (S : (W.baseChange L).toAffine.Point) (hS : p • S = 0) (w268958 : (w063193 W σ S).xRep ≠ S.xRep)
    (ξ : L) (hξ : IsPrimitiveRoot ξ 12) :
    (w.valuation L (w987397 _ (w063193 W σ P₀) / w987397 _ P₀ + 1) < 1 ∧
      w.valuation L ((w284548 _ (w063193 W σ P₀) / w284548 _ P₀) ^ 2 + 1) < 1 ∧
      w.valuation L (W.baseChange L).c₄ ^ 3 = w.valuation L (W.baseChange L).Δ ∧
      w.valuation L (w420111 (W.baseChange L) - 1728) < 1) ∨
    (∃ θ : L, θ ^ 2 + θ + 1 = 0 ∧
      w.valuation L (w987397 _ (w063193 W σ P₀) / w987397 _ P₀ - θ) < 1 ∧
      (w.valuation L (w284548 _ (w063193 W σ P₀) / w284548 _ P₀ - 1) < 1 ∨
        w.valuation L (w284548 _ (w063193 W σ P₀) / w284548 _ P₀ + 1) < 1) ∧
      w.valuation L (W.baseChange L).c₆ ^ 2 = w.valuation L (W.baseChange L).Δ ∧
      w.valuation L (w420111 (W.baseChange L)) < 1) := by
  have w647932 : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hG.hΔ
  have w896554 := w838017 hI w513829 hG P₀ hP₀ w634209
  have w218222 : w987397 _ P₀ ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at w640087; exact w647932 w640087.symm
  have w458178 : w284548 _ P₀ ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at w896554; exact w647932 w896554.symm
  refine w057165 hG hσ w218222 w458178 w640087 w896554 ?_ ?_
    (w760207 hI w513829 hG hσ P₀ hP₀ w634209 w640087 S hS w268958) ξ hξ
  · rw [div_mul_cancel₀ _ w218222, (w353980 W σ P₀).1]
  · rw [div_mul_cancel₀ _ w458178, (w353980 W σ P₀).2]

end w760667

end w660059

end w387988
