module
public import P.M88718

@[expose] public section

noncomputable section

namespace w439130.v648205.w626428

open MvPolynomial
open scoped Polynomial

namespace w891268

theorem w949751 (f : w260135) (z : ℤ × ℤ) :
    ((val f z : ℚ) : ℝ) = aeval ![(z.1 : ℝ), (z.2 : ℝ)] f := by
  unfold val ev
  rw [← MvPolynomial.aeval_eq_eval]
  change algebraMap ℚ ℝ _ = _
  rw [← MvPolynomial.aeval_algebraMap_apply]
  congr 1; ext i; fin_cases i <;> simp

def slice (f : w260135) (u : ℝ) : ℝ[X] := aeval ![Polynomial.C u, Polynomial.X] f

theorem w328206 (f : w260135) (u t : ℝ) : (slice f u).eval t = aeval ![u, t] f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [slice]
  | add p q hp hq => simp_all [slice]
  | mul_X p i hp => fin_cases i <;> simp_all [slice]

theorem w785290 (f : w260135) (u : ℝ) :
    Polynomial.derivative (slice f u) = slice (pderiv 1 f) u := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [slice]
  | add p q hp hq => simp_all [slice]
  | mul_X p i hp => fin_cases i <;> simp_all [slice, Polynomial.derivative_mul, pderiv_X] <;> ring

theorem w061364 (f : w260135) (u : ℝ) (k : ℕ) :
    Polynomial.derivative^[k] (slice f u) = slice ((pderiv 1)^[k] f) u := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, w785290, ih]

theorem w934671 (T : Finset ℤ) (x y : ℝ) (hxy : x ≤ y)
    (h : ∀ n ∈ T, x ≤ (n : ℝ) ∧ (n : ℝ) ≤ y) : (T.card : ℝ) ≤ y - x + 1 := by
  have hsub : T ⊆ Finset.Icc ⌈x⌉ ⌊y⌋ := by
    intro n hn
    rw [Finset.mem_Icc]
    exact ⟨Int.ceil_le.2 (h n hn).1, Int.le_floor.2 (h n hn).2⟩
  have h1 : (T.card : ℤ) ≤ max (⌊y⌋ + 1 - ⌈x⌉) 0 := by
    rw [← Int.toNat_eq_max, ← Int.card_Icc]
    exact_mod_cast Finset.card_le_card hsub
  have h2 : ((max (⌊y⌋ + 1 - ⌈x⌉) 0 : ℤ) : ℝ) ≤ y - x + 1 := by
    push_cast
    refine max_le ?_ (by linarith)
    have := Int.floor_le y
    have := Int.le_ceil x
    linarith
  calc (T.card : ℝ) = ((T.card : ℤ) : ℝ) := by norm_cast
    _ ≤ _ := by exact_mod_cast h1
    _ ≤ _ := h2

theorem w816384 (T : Finset (ℤ × ℤ)) (x y M : ℝ) (hxy : x ≤ y)
    (hu : ∀ z ∈ T, x ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ y)
    (hM : ∀ u : ℤ, (((T.filter fun z => z.1 = u).image Prod.snd).card : ℝ) ≤ M) :
    (T.card : ℝ) ≤ (y - x + 1) * M := by
  classical
  have w646646 : 0 ≤ M := le_trans (Nat.cast_nonneg _) (hM 0)
  rw [Finset.card_eq_sum_card_image Prod.fst T]
  push_cast
  have w423081 : ∀ u ∈ T.image Prod.fst, ((T.filter fun z => z.1 = u).card : ℝ) ≤ M := by
    intro u _
    rw [← Finset.card_image_of_injOn (f := Prod.snd)]
    · exact hM u
    · intro p hp q hq h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) h
  have w102701 : ((T.image Prod.fst).card : ℝ) ≤ y - x + 1 := by
    refine w934671 _ x y hxy ?_
    intro n hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hn
    exact hu z hz
  calc ∑ u ∈ T.image Prod.fst, ((T.filter fun z => z.1 = u).card : ℝ)
      ≤ (T.image Prod.fst).card • M := Finset.sum_le_card_nsmul _ _ _ w423081
    _ = (T.image Prod.fst).card * M := nsmul_eq_mul _ _
    _ ≤ (y - x + 1) * M := mul_le_mul_of_nonneg_right w102701 w646646

theorem w726560 {a κ l u v : ℝ} :
    |u - a * v ^ l| ≤ κ * v ^ l ↔ (a - κ) * v ^ l ≤ u ∧ u ≤ (a + κ) * v ^ l := by
  rw [abs_sub_le_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem w192787 (v C K e ε m F G : ℝ) (k : ℕ) (w573381 : 1 ≤ v) (hK : 0 ≤ K)
    (he : 0 < e) (w800715 : e * v ^ m ≤ G) (w974735 : G ≤ (C * (K * v) ^ ε) ^ k * (2 * v) ^ k * F) :
    v ^ (m - ε * k - k) ≤ C ^ k * K ^ (ε * k) * 2 ^ k / e * F := by
  have w961853 : 0 < v := by linarith
  have hw : 0 < v ^ (ε * k + k : ℝ) := Real.rpow_pos_of_pos w961853 _
  have key : (C * (K * v) ^ ε) ^ k * (2 * v) ^ k =
      C ^ k * K ^ (ε * k) * 2 ^ k * v ^ (ε * k + k : ℝ) := by
    rw [Real.mul_rpow hK w961853.le, mul_pow, mul_pow, mul_pow, ← Real.rpow_mul_natCast hK,
      ← Real.rpow_mul_natCast w961853.le, Real.rpow_add w961853, Real.rpow_natCast]
    ring
  have hsplit : v ^ m = v ^ (m - ε * k - k) * v ^ (ε * k + k : ℝ) := by
    rw [← Real.rpow_add w961853]
    ring_nf
  have h3 : (e * v ^ (m - ε * k - k)) * v ^ (ε * k + k : ℝ) ≤
      (C ^ k * K ^ (ε * k) * 2 ^ k * F) * v ^ (ε * k + k : ℝ) := by
    have := w800715.trans (w974735.trans_eq (by rw [key]))
    rw [hsplit] at this
    linarith
  have h4 := le_of_mul_le_mul_right h3 hw
  rw [div_mul_eq_mul_div, le_div_iff₀ he]
  linarith


theorem w785592 (l μ ρ e w779472 C1 w797563 B N card : ℝ) (k : ℕ) (hk : 0 < k) (hl : 0 < l)
    (hμ : l + k * (1 + l) < μ) (hρ : l < ρ) (he : 0 < e) (hCs : 0 ≤ w779472) (w821773 : 0 < C1)
    (hKu : 0 ≤ w797563) (hB : 1 ≤ B) (hN : 1 ≤ N) (hBN : B ^ ρ ≤ C1 * N)
    (h1 : card ≤ w797563 * B ^ l * (B + 1))
    (h2 : card ≤ w797563 * B ^ l * (w779472 * (1 + (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ)))) :
    card ≤ (2 * w797563 + w797563 * w779472 * (C1 ^ (l / ρ) + e ^ (-(1 / k : ℝ)))) *
      N ^ (1 - min (1 - l / ρ) (1 - (1 + l) / μ)) := by
  have w370123 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w401770 : 0 < ρ := by linarith
  have hμ0 : 0 < μ := by nlinarith
  have hB0 : 0 < B := by linarith
  have w595136 : 0 < N := by linarith
  set δ := min (1 - l / ρ) (1 - (1 + l) / μ) with hδ
  have hA : N ^ ((1 + l) / μ) ≤ N ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith [min_le_right (1 - l / ρ) (1 - (1 + l) / μ)])
  have hA' : N ^ (l / ρ) ≤ N ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith [min_le_left (1 - l / ρ) (1 - (1 + l) / μ)])
  have w070265 : 0 ≤ N ^ (1 - δ) := Real.rpow_nonneg w595136.le _
  have w222776 : 1 ≤ B ^ l := Real.one_le_rpow hB hl.le
  have w902090 : 0 ≤ C1 ^ (l / ρ) := Real.rpow_nonneg w821773.le _
  have w681963 : 0 ≤ e ^ (-(1 / k : ℝ)) := Real.rpow_nonneg he.le _
  have w220781 : 0 ≤ w797563 * w779472 * (C1 ^ (l / ρ) + e ^ (-(1 / k : ℝ))) * N ^ (1 - δ) := by positivity
  by_cases w869464 : B ^ μ ≤ N
  · have e1 : B ^ l * B = (B ^ μ) ^ ((1 + l) / μ) := by
      rw [← Real.rpow_mul hB0.le, mul_div_cancel₀ _ hμ0.ne', Real.rpow_add hB0, Real.rpow_one]
      ring
    have e2 : (B ^ μ) ^ ((1 + l) / μ) ≤ N ^ ((1 + l) / μ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) w869464 (by positivity)
    have w694113 : B ^ l * (B + 1) ≤ 2 * N ^ (1 - δ) := by nlinarith
    calc card ≤ w797563 * B ^ l * (B + 1) := h1
      _ = w797563 * (B ^ l * (B + 1)) := by ring
      _ ≤ w797563 * (2 * N ^ (1 - δ)) := mul_le_mul_of_nonneg_left w694113 hKu
      _ ≤ _ := by nlinarith
  · rw [not_le] at w869464
    have f1 : B ^ l ≤ C1 ^ (l / ρ) * N ^ (1 - δ) := by
      have : B ^ l = (B ^ ρ) ^ (l / ρ) := by
        rw [← Real.rpow_mul hB0.le, mul_div_cancel₀ _ w401770.ne']
      rw [this]
      calc (B ^ ρ) ^ (l / ρ) ≤ (C1 * N) ^ (l / ρ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) hBN (by positivity)
        _ = C1 ^ (l / ρ) * N ^ (l / ρ) := Real.mul_rpow w821773.le w595136.le
        _ ≤ _ := mul_le_mul_of_nonneg_left hA' w902090
    have f2 : B ^ l * (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ) ≤ e ^ (-(1 / k : ℝ)) * N ^ (1 - δ) := by
      have w532320 : (0 : ℝ) < k := by linarith
      set β : ℝ := l - (μ - k) * (1 / k) with hβ
      have w814361 : β ≤ 0 := by
        rw [hβ]
        have : (μ - k) * (1 / k) = (μ - k) / k := by ring
        rw [this, sub_nonpos, le_div_iff₀ w532320]
        nlinarith
      have g1 : B ^ l * (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ) =
          e ^ (-(1 / k : ℝ)) * (N ^ (1 / k : ℝ) * B ^ β) := by
        rw [Real.div_rpow w595136.le (by positivity), Real.mul_rpow he.le (by positivity),
          ← Real.rpow_mul hB0.le, Real.rpow_neg he.le, hβ, Real.rpow_sub hB0]
        field_simp
      have w609671 : N ^ (1 / μ) ≤ B := by
        calc N ^ (1 / μ) ≤ (B ^ μ) ^ (1 / μ) :=
              Real.rpow_le_rpow w595136.le w869464.le (by positivity)
          _ = B := by rw [← Real.rpow_mul hB0.le, mul_one_div_cancel hμ0.ne', Real.rpow_one]
      have g2 : B ^ β ≤ (N ^ (1 / μ)) ^ β :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos w595136 _) w609671 w814361
      have w731638 : N ^ (1 / k : ℝ) * (N ^ (1 / μ)) ^ β = N ^ ((1 + l) / μ) := by
        rw [← Real.rpow_mul w595136.le, ← Real.rpow_add w595136, hβ]
        congr 1
        field_simp
        ring
      rw [g1]
      refine mul_le_mul_of_nonneg_left ?_ w681963
      calc N ^ (1 / k : ℝ) * B ^ β ≤ N ^ (1 / k : ℝ) * (N ^ (1 / μ)) ^ β :=
            mul_le_mul_of_nonneg_left g2 (Real.rpow_nonneg w595136.le _)
        _ = _ := w731638
        _ ≤ _ := hA
    have hX : 0 ≤ (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ) := Real.rpow_nonneg (by positivity) _
    calc card ≤ w797563 * B ^ l * (w779472 * (1 + (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ))) := h2
      _ = w797563 * w779472 * (B ^ l + B ^ l * (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ)) := by ring
      _ ≤ w797563 * w779472 * (C1 ^ (l / ρ) * N ^ (1 - δ) + e ^ (-(1 / k : ℝ)) * N ^ (1 - δ)) := by
        gcongr
      _ ≤ _ := by nlinarith


theorem v050269 (f : w260135) (lam μ : ℚ) (a κ c e C ε : ℝ) (k : ℕ)
    (w239942 : (lam : ℝ) ≤ 1) (hκ : 0 < κ) (w372949 : κ < a) (hc : 1 ≤ c) (he : 0 < e) (hC : 1 ≤ C)
    (hε : 0 < ε)
    (w800715 : ∀ u v : ℝ, |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
      e * v ^ ((μ : ℝ) - k * lam) ≤ |aeval ![u, v] ((pderiv 0)^[k] f)|)
    (z : ℤ × ℤ) (hz : ((z.1 : ℚ), (z.2 : ℚ)) ∈ w447486 lam a κ c)
    (w974735 : |(val ((pderiv 0)^[k] f) z : ℝ)| ≤
      (C * v115716 z ^ ε) ^ k * (1 + |(z.2 : ℝ)|) ^ k * |(val f z : ℝ)|) :
    (z.2 : ℝ) ^ ((μ : ℝ) - k * lam - ε * k - k) ≤
      C ^ k * (2 + a + κ) ^ (ε * k) * 2 ^ k / e * |(val f z : ℝ)| := by
  simp only [w447486, Set.mem_ofPred_eq, Rat.cast_intCast] at hz
  obtain ⟨w922698, hz2⟩ := hz
  have w573381 : 1 ≤ (z.2 : ℝ) := by linarith
  have w961853 : 0 < (z.2 : ℝ) := by linarith
  have w013595 : (z.2 : ℝ) ^ (lam : ℝ) ≤ z.2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le w573381 w239942
  have w010279 : 0 < (z.2 : ℝ) ^ (lam : ℝ) := Real.rpow_pos_of_pos w961853 _
  obtain ⟨hu1, hu2⟩ := w726560.1 w922698
  have hu0 : 0 < (z.1 : ℝ) := lt_of_lt_of_le (mul_pos (by linarith) w010279) hu1
  have w809678 : 0 ≤ v115716 z := by unfold v115716; positivity
  have w240261 : v115716 z ≤ (2 + a + κ) * z.2 := by
    unfold v115716
    rw [abs_of_pos hu0, abs_of_pos w961853]
    nlinarith
  refine w192787 (z.2 : ℝ) C (2 + a + κ) e ε _ _ _ k w573381 (by linarith) he
    (w800715 _ _ w922698 hz2) ?_
  rw [← w949751]
  refine w974735.trans ?_
  have w819175 : 0 ≤ C := by linarith
  have h2 : 1 + |(z.2 : ℝ)| ≤ 2 * z.2 := by rw [abs_of_pos w961853]; linarith
  have h3 : v115716 z ^ ε ≤ ((2 + a + κ) * z.2) ^ ε := Real.rpow_le_rpow w809678 w240261 hε.le
  have h4 : 0 ≤ ((2 + a + κ) * (z.2 : ℝ)) ^ ε := Real.rpow_nonneg (by nlinarith) _
  have h5 : 0 ≤ (C * ((2 + a + κ) * (z.2 : ℝ)) ^ ε) ^ k := pow_nonneg (mul_nonneg w819175 h4) k
  gcongr


theorem w326524 (f : w260135) (lam μ : ℚ) (a κ c e w779472 B N : ℝ) (k : ℕ) (u : ℤ)
    (hl : 0 < (lam : ℝ)) (hκ : 0 < κ) (w372949 : κ < a) (he : 0 < e) (hB : 1 ≤ B) (hN : 0 ≤ N)
    (w882351 : (k : ℝ) < μ)
    (w800715 : ∀ u v : ℝ, |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
      e * v ^ ((μ : ℝ) - k) ≤ |aeval ![u, v] ((pderiv 1)^[k] f)|)
    (hCs : ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
      (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[k] g).eval t|) →
      (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) →
        (T.card : ℝ) ≤ w779472 * (1 + (N / L) ^ (1 / k : ℝ)))
    (V : Finset ℤ)
    (hV : ∀ v ∈ V, |(u : ℝ) - a * (v : ℝ) ^ (lam : ℝ)| ≤ κ * (v : ℝ) ^ (lam : ℝ) ∧ c < v ∧
      B ≤ v ∧ |aeval ![(u : ℝ), (v : ℝ)] f| ≤ N) :
    (V.card : ℝ) ≤ w779472 * (1 + (N / (e * B ^ ((μ : ℝ) - k))) ^ (1 / k : ℝ)) := by
  have hL : 0 < e * B ^ ((μ : ℝ) - k) := mul_pos he (Real.rpow_pos_of_pos (by linarith) _)
  rcases V.eq_empty_or_nonempty with rfl | w713276
  · have := hCs 0 1 0 (e * B ^ ((μ : ℝ) - k)) N ∅ hL hN
      (by intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1, ht.2]) (by simp)
    simpa using this
  · refine hCs (slice f u) (V.min' w713276) (V.max' w713276) _ N V hL hN ?_ ?_
    · intro t ht
      rw [w061364, w328206]
      obtain ⟨h1, h2⟩ := ht
      obtain ⟨w895078, w783841, w710043, -⟩ := hV _ (V.min'_mem w713276)
      obtain ⟨w388882, -, -, -⟩ := hV _ (V.max'_mem w713276)
      have w371273 : B ≤ t := le_trans w710043 h1
      have w846707 : 0 < t := by linarith
      have hm0 : (0 : ℝ) ≤ (V.min' w713276 : ℝ) := by linarith
      have w226034 : |(u : ℝ) - a * t ^ (lam : ℝ)| ≤ κ * t ^ (lam : ℝ) := by
        rw [w726560] at w895078 w388882 ⊢
        have m1 : ((V.min' w713276 : ℤ) : ℝ) ^ (lam : ℝ) ≤ t ^ (lam : ℝ) :=
          Real.rpow_le_rpow hm0 h1 hl.le
        have w066881 : t ^ (lam : ℝ) ≤ ((V.max' w713276 : ℤ) : ℝ) ^ (lam : ℝ) :=
          Real.rpow_le_rpow w846707.le h2 hl.le
        have w894543 := mul_le_mul_of_nonneg_left m1 (by linarith : (0 : ℝ) ≤ a + κ)
        have w258653 := mul_le_mul_of_nonneg_left w066881 (by linarith : (0 : ℝ) ≤ a - κ)
        constructor <;> linarith [w895078.2, w388882.1]
      calc e * B ^ ((μ : ℝ) - k) ≤ e * t ^ ((μ : ℝ) - k) := by
            gcongr
        _ ≤ _ := w800715 _ _ w226034 (by linarith)
    · intro n hn
      refine ⟨⟨by exact_mod_cast V.min'_le n hn, by exact_mod_cast V.le_max' n hn⟩, ?_⟩
      rw [w328206]
      exact (hV n hn).2.2.2


theorem v708517 (f : w260135) (lam μ : ℚ) (a κ c e w779472 B N : ℝ) (k : ℕ) (hl : 0 < (lam : ℝ))
    (w239942 : (lam : ℝ) ≤ 1) (hκ : 0 < κ) (w372949 : κ < a) (he : 0 < e) (hB : 1 ≤ B) (hN : 0 ≤ N)
    (w882351 : (k : ℝ) < μ)
    (w800715 : ∀ u v : ℝ, |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
      e * v ^ ((μ : ℝ) - k) ≤ |aeval ![u, v] ((pderiv 1)^[k] f)|)
    (hCs : ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
      (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[k] g).eval t|) →
      (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) →
        (T.card : ℝ) ≤ w779472 * (1 + (N / L) ^ (1 / k : ℝ)))
    (T : Finset (ℤ × ℤ))
    (hT : ∀ z ∈ T, |(z.1 : ℝ) - a * (z.2 : ℝ) ^ (lam : ℝ)| ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) ∧
      c < z.2 ∧ B ≤ z.2 ∧ (z.2 : ℝ) ≤ 2 * B ∧ |aeval ![(z.1 : ℝ), (z.2 : ℝ)] f| ≤ N) :
    (T.card : ℝ) ≤ (a + 3 * κ + 1) * B ^ (lam : ℝ) * (B + 1) ∧
      (T.card : ℝ) ≤ (a + 3 * κ + 1) * B ^ (lam : ℝ) *
        (w779472 * (1 + (N / (e * B ^ ((μ : ℝ) - k))) ^ (1 / k : ℝ))) := by
  have hB0 : 0 < B := by linarith
  have w222776 : 1 ≤ B ^ (lam : ℝ) := Real.one_le_rpow hB hl.le
  have w126279 : (2 * B) ^ (lam : ℝ) ≤ 2 * B ^ (lam : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hB0.le]
    have : (2 : ℝ) ^ (lam : ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) w239942
    nlinarith [Real.rpow_pos_of_pos hB0 (lam : ℝ)]
  have hxy : (a - κ) * B ^ (lam : ℝ) ≤ (a + κ) * (2 * B ^ (lam : ℝ)) := by nlinarith
  have hu : ∀ z ∈ T, (a - κ) * B ^ (lam : ℝ) ≤ (z.1 : ℝ) ∧
      (z.1 : ℝ) ≤ (a + κ) * (2 * B ^ (lam : ℝ)) := by
    intro z hz
    obtain ⟨h1, -, h3, h4, -⟩ := hT z hz
    obtain ⟨l1, w079641⟩ := w726560.1 h1
    have p1 : B ^ (lam : ℝ) ≤ (z.2 : ℝ) ^ (lam : ℝ) := Real.rpow_le_rpow hB0.le h3 hl.le
    have p2 : (z.2 : ℝ) ^ (lam : ℝ) ≤ (2 * B) ^ (lam : ℝ) :=
      Real.rpow_le_rpow (by linarith) h4 hl.le
    have w087246 := mul_le_mul_of_nonneg_left p1 (by linarith : (0 : ℝ) ≤ a - κ)
    have w105579 := mul_le_mul_of_nonneg_left (p2.trans w126279) (by linarith : (0 : ℝ) ≤ a + κ)
    constructor <;> linarith
  have hlen : (a + κ) * (2 * B ^ (lam : ℝ)) - (a - κ) * B ^ (lam : ℝ) + 1 ≤
      (a + 3 * κ + 1) * B ^ (lam : ℝ) := by nlinarith
  have hM1 : ∀ u : ℤ, (((T.filter fun z => z.1 = u).image Prod.snd).card : ℝ) ≤ B + 1 := by
    intro u
    have := w934671 ((T.filter fun z => z.1 = u).image Prod.snd) B (2 * B)
      (by linarith) (by
        intro n hn
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hn
        have := hT z (Finset.mem_filter.1 hz).1
        exact ⟨this.2.2.1, this.2.2.2.1⟩)
    linarith
  have hM2 : ∀ u : ℤ, (((T.filter fun z => z.1 = u).image Prod.snd).card : ℝ) ≤
      w779472 * (1 + (N / (e * B ^ ((μ : ℝ) - k))) ^ (1 / k : ℝ)) := by
    intro u
    refine w326524 f lam μ a κ c e w779472 B N k u hl hκ w372949 he hB hN w882351 w800715 hCs _ ?_
    intro v w573381
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 w573381
    obtain ⟨w650175, hzu⟩ := Finset.mem_filter.1 hz
    obtain ⟨h1, h2, h3, -, h5⟩ := hT z w650175
    subst hzu
    exact ⟨h1, h2, h3, h5⟩
  have w844882 := w816384 T _ _ _ hxy hu hM1
  have w376228 := w816384 T _ _ _ hxy hu hM2
  constructor
  · exact w844882.trans (mul_le_mul_of_nonneg_right hlen (by linarith))
  · exact w376228.trans (mul_le_mul_of_nonneg_right hlen (le_trans (Nat.cast_nonneg _) (hM2 0)))

end w891268

open w891268 in
theorem w923725 : w045873 := by
  intro w436837 w215061 hSub w039027 f lam μ a hTop w605702 w585435 ha hk hμ
  obtain ⟨κ, c, e, hκ, w372949, hc, he, hT⟩ := w039027 f lam μ a hTop w605702 ha
  set k := v490912 f lam μ a with w082246
  have w532320 : 0 < k := hk
  have hl : (0 : ℝ) < lam := by exact_mod_cast w605702
  have w239942 : (lam : ℝ) ≤ 1 := by exact_mod_cast w585435
  have w592289 : (lam : ℝ) + k * (1 + lam) < μ := by exact_mod_cast hμ
  have w370123 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w655185 : κ < a := by linarith
  have w882351 : (k : ℝ) < μ := by nlinarith
  set ε : ℝ := (μ - k * (1 + lam) - lam) / (2 * k) with w262948
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  obtain ⟨H, C, hH, hC, w862800⟩ := w436837 f ε hε
  obtain ⟨w779472, hCs⟩ := hSub k w532320
  have w656579 : 0 ≤ w779472 := by
    have := hCs 0 1 0 1 0 ∅ one_pos le_rfl
      (by intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1, ht.2]) (by simp)
    rw [zero_div, Real.zero_rpow (by positivity), add_zero, mul_one, Finset.card_empty,
      Nat.cast_zero] at this
    exact this
  set ρ : ℝ := (μ : ℝ) - k * lam - ε * k - k with w782590
  have hρ : (lam : ℝ) < ρ := by
    have : ε * k = (μ - k * (1 + lam) - lam) / 2 := by
      rw [w262948]
      field_simp
    rw [w782590, this]
    linarith
  have w401770 : 0 < ρ := by linarith
  set C1 : ℝ := C ^ k * (2 + a + κ) ^ (ε * k) * 2 ^ k / e with w674109
  have w821773 : 0 < C1 := by
    have : 0 < 2 + a + κ := by linarith
    positivity
  have w244452 : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ w447486 lam a κ c → val H z ≠ 0 →
      (z.2 : ℝ) ^ ρ ≤ C1 * |(val f z : ℝ)| := by
    intro z hz w387121
    have w974735 := w862800 z w387121 k 0
    simp only [Function.iterate_zero_apply, add_zero, pow_zero, mul_one] at w974735
    exact v050269 f lam μ a κ c e C ε k w239942 hκ w655185 hc he hC hε
      (fun u v h1 h2 => (hT u v h1 h2).1) z hz w974735
  set δ : ℝ := min (1 - lam / ρ) (1 - (1 + lam) / μ) with w930953
  have hδ : 0 < δ := lt_min (by rw [sub_pos, div_lt_one w401770]; exact hρ)
    (by rw [sub_pos, div_lt_one (by linarith)]; nlinarith)
  set w797563 : ℝ := a + 3 * κ + 1 with hKu
  set K2 : ℝ := 2 * w797563 + w797563 * w779472 * (C1 ^ ((lam : ℝ) / ρ) + e ^ (-(1 / k : ℝ))) with hK2
  refine ⟨κ, c, hκ, by linarith, ?_⟩
  refine w215061 f H (w447486 lam a κ c) δ (max K2 (C1 ^ (1 / ρ))) (1 / ρ) hH hδ ?_ ?_ ?_
  · intro z hz
    simp only [w447486, Set.mem_ofPred_eq] at hz
    have : (1 : ℝ) < z.2 := by linarith [hz.2]
    exact_mod_cast this.le
  · intro z hz w387121
    have h1 := w244452 z hz w387121
    simp only [w447486, Set.mem_ofPred_eq, Rat.cast_intCast] at hz
    have w961853 : 0 < (z.2 : ℝ) := by linarith [hz.2]
    have hF : 0 ≤ |(val f z : ℝ)| := abs_nonneg _
    calc (z.2 : ℝ) = ((z.2 : ℝ) ^ ρ) ^ (1 / ρ) := by
          rw [← Real.rpow_mul w961853.le, mul_one_div_cancel w401770.ne', Real.rpow_one]
      _ ≤ (C1 * (1 + |(val f z : ℝ)|)) ^ (1 / ρ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg w961853.le _) (h1.trans (by nlinarith)) (by positivity)
      _ = C1 ^ (1 / ρ) * (1 + |(val f z : ℝ)|) ^ (1 / ρ) := Real.mul_rpow w821773.le (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)
  · intro N B hN hB T hTm
    have w810971 := v708517 f lam μ a κ c e w779472 B N k hl w239942 hκ w655185 he hB (by linarith) w882351
      (fun u v h1 h2 => (hT u v h1 h2).2) hCs T (by
        intro z hz
        obtain ⟨w055033, -, w830813, w071398, w718948⟩ := hTm z hz
        simp only [w447486, Set.mem_ofPred_eq, Rat.cast_intCast] at w055033
        rw [w949751] at w830813
        exact ⟨w055033.1, w055033.2, w071398, w718948, w830813⟩)
    have w070265 : 0 ≤ N ^ (1 - δ) := Real.rpow_nonneg (by linarith) _
    rcases T.eq_empty_or_nonempty with w706548 | ⟨z, hz⟩
    · rw [w706548, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (le_max_of_le_right (Real.rpow_nonneg w821773.le _)) w070265
    · obtain ⟨w055033, w787437, w830813, w552476, -⟩ := hTm z hz
      have hBN : B ^ ρ ≤ C1 * N := by
        calc B ^ ρ ≤ (z.2 : ℝ) ^ ρ := Real.rpow_le_rpow (by linarith) w552476 w401770.le
          _ ≤ C1 * |(val f z : ℝ)| := w244452 z w055033 w787437
          _ ≤ C1 * N := mul_le_mul_of_nonneg_left w830813 w821773.le
      have := w785592 lam μ ρ e w779472 C1 w797563 B N T.card k w532320 hl w592289 hρ he w656579 w821773
        (by linarith) hB hN hBN w810971.1 w810971.2
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) w070265)

end w439130.v648205.w626428
