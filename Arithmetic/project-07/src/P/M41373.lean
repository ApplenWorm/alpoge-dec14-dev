module
public import P.M97019
public import P.M57459

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428
open MvPolynomial

namespace w835761

theorem w702192 (G : w260135) (x y : ℚ) :
    ((eval ![x, y] G : ℚ) : ℝ) = aeval ![(x : ℝ), (y : ℝ)] G := by
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

theorem w425388 (G : w260135) (z : ℤ × ℤ) : ((val G z : ℚ) : ℝ) = aeval ![(z.1 : ℝ), (z.2 : ℝ)] G := by
  rw [val, ev, w702192]
  simp

theorem w909873 (P : Polynomial ℝ) (x y L : ℝ)
    (hL : ∀ t, min x y ≤ t → t ≤ max x y → L ≤ |P.derivative.eval t|) :
    L * |x - y| ≤ |P.eval x - P.eval y| := by
  wlog hxy : x < y generalizing x y
  · rcases (not_lt.1 hxy).lt_or_eq with h | rfl
    · have := this y x (fun t h1 h2 => hL t (by rwa [min_comm]) (by rwa [max_comm])) h
      rwa [abs_sub_comm y x, abs_sub_comm (P.eval y)] at this
    · simp
  obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_eq_slope (fun t => P.eval t)
    (fun t => P.derivative.eval t) hxy P.continuous.continuousOn (fun t _ => P.hasDerivAt t)
  have hyx : 0 < y - x := sub_pos.2 hxy
  have hL' := hL c (by rw [min_eq_left hxy.le]; exact hc.1.le)
    (by rw [max_eq_right hxy.le]; exact hc.2.le)
  have hd' : P.eval y - P.eval x = P.derivative.eval c * (y - x) := by
    rw [hd, div_mul_cancel₀ _ hyx.ne']
  rw [abs_sub_comm x y, abs_of_pos hyx, abs_sub_comm, hd', abs_mul, abs_of_pos hyx]
  exact mul_le_mul_of_nonneg_right hL' hyx.le

theorem w890092 (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  rw [abs_le]
  constructor <;> linarith [neg_abs_le x, le_abs_self x, neg_abs_le y, le_abs_self y]


theorem w950986 (f H : w260135) (k : ℕ) (hk : 1 ≤ k) (a b w702044 w269957 c0 e0 w189078 : ℝ) (ha : 0 < a)
    (w336326 : 0 < w269957) (hc0 : 1 ≤ c0) (he0 : 0 < e0) (w190810 : 1 ≤ w189078)
    (w594884 : ∀ v : ℝ, 1 ≤ v → |aeval ![a * v + b, v] ((pderiv 0)^[k - 1] f)| ≤ w702044 * v ^ k)
    (w800715 : ∀ u v : ℝ, |u - a * v| ≤ w269957 * v → c0 < v →
      e0 * v ^ (k + 1) ≤ |aeval ![u, v] ((pderiv 0)^[k] f)|)
    (hch : ∀ z, val H z ≠ 0 → ∀ i j : ℕ, |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
      (w189078 * v115716 z ^ (1 / (4 * (k : ℝ)))) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i * (1 + |(z.1 : ℝ)|) ^ j *
        |(val f z : ℝ)|)
    (z : ℤ × ℤ) (hz : ((z.1 : ℚ), (z.2 : ℚ)) ∈ w447486 1 a (w269957 / 2) (c0 + 2 * |b| / w269957))
    (w387121 : val H z ≠ 0) :
    1 ≤ (z.2 : ℝ) ∧ |(z.1 : ℝ) - a * z.2| ≤ w269957 / 2 * z.2 ∧ v115716 z ≤ (2 + a + w269957) * z.2 ∧
      (z.2 : ℝ) ^ 3 ≤ (w189078 ^ k * 2 ^ k) ^ 4 * (2 + a + w269957) / e0 ^ 4 * |(val f z : ℝ)| ^ 4 ∧
      e0 * (z.2 : ℝ) ^ (k + 1) * |(z.1 : ℝ) - a * z.2 - b| ≤
        w189078 ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) * v115716 z ^ (1 / 4 : ℝ) * |(val f z : ℝ)| +
          |w702044| * (z.2 : ℝ) ^ k := by
  have w532320 : (0 : ℝ) < k := by exact_mod_cast hk
  have hcb : 0 ≤ 2 * |b| / w269957 := by positivity
  simp only [w447486, Set.mem_ofPred_eq, Rat.cast_intCast, Rat.cast_one, Real.rpow_one] at hz
  obtain ⟨w922698, hz2⟩ := hz
  rw [w425388]
  obtain ⟨U, hU⟩ : ∃ U : ℝ, (z.1 : ℝ) = U := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ, (z.2 : ℝ) = V := ⟨_, rfl⟩
  have w240261 : v115716 z = 1 + |U| + |V| := by rw [v115716, hU, hV]
  simp only [hU, hV] at w922698 hz2 ⊢
  have hV1 : 1 ≤ V := by linarith
  have hV0 : 0 < V := by linarith
  have w674983 : c0 < V := by linarith
  have w632953 : |b| ≤ w269957 / 2 * V := by
    have h1 : 2 * |b| / w269957 < V := by linarith
    rw [div_lt_iff₀ w336326] at h1
    linarith
  have w480446 : v115716 z ≤ (2 + a + w269957) * V := by
    rw [w240261, abs_of_pos hV0]
    have w611282 : 0 < a * V := by positivity
    have h1 : |U| ≤ a * V + w269957 / 2 * V := by
      have := abs_le.1 w922698
      rw [abs_le]
      constructor <;> nlinarith [this.1, this.2]
    nlinarith
  have w450802 : 1 ≤ v115716 z := by rw [w240261]; linarith [abs_nonneg U, abs_nonneg V]
  have w809678 : 0 ≤ v115716 z := by linarith
  have hchain : ∀ i, i ≤ k → |aeval ![U, V] ((pderiv 0)^[i] f)| ≤
      w189078 ^ i * (2 * V) ^ i * v115716 z ^ (1 / 4 : ℝ) * |aeval ![U, V] f| := by
    intro i hi
    have h := hch z w387121 i 0
    simp only [Function.iterate_zero, id, add_zero, pow_zero, mul_one, w425388, hU, hV] at h
    refine h.trans ?_
    rw [mul_pow, ← Real.rpow_natCast (v115716 z ^ _), ← Real.rpow_mul w809678, abs_of_pos hV0]
    have h1 : v115716 z ^ (1 / (4 * (k : ℝ)) * (i : ℝ)) ≤ v115716 z ^ (1 / 4 : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le w450802 ?_
      have : (i : ℝ) ≤ k := by exact_mod_cast hi
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h2 : (1 + V) ^ i ≤ (2 * V) ^ i := pow_le_pow_left₀ (by linarith) (by linarith) i
    have h3 : 0 ≤ v115716 z ^ (1 / (4 * (k : ℝ)) * (i : ℝ)) := Real.rpow_nonneg w809678 _
    have h4 : 0 ≤ w189078 ^ i := by positivity
    calc w189078 ^ i * v115716 z ^ (1 / (4 * (k : ℝ)) * (i : ℝ)) * (1 + V) ^ i * |aeval ![U, V] f|
        ≤ w189078 ^ i * v115716 z ^ (1 / 4 : ℝ) * (2 * V) ^ i * |aeval ![U, V] f| := by
          gcongr
      _ = _ := by ring
  have w667263 := w800715 U V (w922698.trans (by nlinarith)) w674983
  refine ⟨hV1, w922698, w480446, ?_, ?_⟩
  · have h1 := w667263.trans (hchain k le_rfl)
    have w774620 : 0 < V ^ k := by positivity
    have h2 : e0 * V ≤ w189078 ^ k * 2 ^ k * v115716 z ^ (1 / 4 : ℝ) * |aeval ![U, V] f| := by
      rw [mul_pow, pow_succ] at h1
      refine le_of_mul_le_mul_left ?_ w774620
      linarith
    have w012733 : (v115716 z ^ (1 / 4 : ℝ)) ^ 4 = v115716 z := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul w809678]; norm_num
    have h3 : (e0 * V) ^ 4 ≤ (w189078 ^ k * 2 ^ k) ^ 4 * v115716 z * |aeval ![U, V] f| ^ 4 := by
      have := pow_le_pow_left₀ (by positivity) h2 4
      rwa [show (w189078 ^ k * 2 ^ k * v115716 z ^ (1 / 4 : ℝ) * |aeval ![U, V] f|) ^ 4 =
        (w189078 ^ k * 2 ^ k) ^ 4 * (v115716 z ^ (1 / 4 : ℝ)) ^ 4 * |aeval ![U, V] f| ^ 4 by ring,
        w012733] at this
    have h4 : (e0 * V) ^ 4 ≤ (w189078 ^ k * 2 ^ k) ^ 4 * ((2 + a + w269957) * V) * |aeval ![U, V] f| ^ 4 :=
      h3.trans (by gcongr)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ hV0
    linarith
  · have hgk : pderiv 0 ((pderiv 0)^[k - 1] f) = (pderiv 0)^[k] f := by
      rw [← Function.iterate_succ_apply' (pderiv 0), Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
    have w495259 := w909873 (w075582 V ((pderiv 0)^[k - 1] f)) U (a * V + b) (e0 * V ^ (k + 1))
      (fun t w038255 w342257 => by
        rw [w958673, hgk, w823874]
        refine w800715 t V ?_ w674983
        have l1 : a * V - w269957 / 2 * V ≤ t :=
          le_trans (le_min (by linarith [(abs_le.1 w922698).1]) (by linarith [(abs_le.1 w632953).1])) w038255
        have w079641 : t ≤ a * V + w269957 / 2 * V :=
          le_trans w342257 (max_le (by linarith [(abs_le.1 w922698).2]) (by linarith [(abs_le.1 w632953).2]))
        rw [abs_le]
        constructor <;> nlinarith)
    rw [w823874, w823874] at w495259
    have hg1 := hchain (k - 1) (by omega)
    have hg2 := w594884 V hV1
    have w450429 : w702044 * V ^ k ≤ |w702044| * V ^ k :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    rw [sub_sub]
    refine w495259.trans ((w890092 _ _).trans ?_)
    linarith

theorem w794345 {V F K : ℝ} (hF : 0 ≤ F) (h : V ^ 3 ≤ K * F ^ 4) :
    V ≤ max 1 K * (1 + F) ^ 2 := by
  have hM1 : (1 : ℝ) ≤ max 1 K := le_max_left _ _
  have w315479 : K ≤ max 1 K := le_max_right _ _
  by_contra hcon
  push Not at hcon
  have h1 := pow_lt_pow_left₀ hcon (by positivity) (by norm_num : (3 : ℕ) ≠ 0)
  have h2 : F ^ 4 ≤ ((1 + F) ^ 2) ^ 3 :=
    calc F ^ 4 ≤ (1 + F) ^ 4 := pow_le_pow_left₀ hF (by linarith) 4
      _ ≤ (1 + F) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = ((1 + F) ^ 2) ^ 3 := by ring
  have h3 : K * F ^ 4 ≤ (max 1 K * (1 + F) ^ 2) ^ 3 := by
    rw [mul_pow]
    exact mul_le_mul (w315479.trans (le_self_pow₀ hM1 (by norm_num))) h2 (by positivity) (by positivity)
  linarith

theorem w519395 (f H : w260135) (k : ℕ) (S : Set (ℚ × ℚ)) (a b w702044 w269957 e0 w189078 w230289 w779472 w056596 K1 K2 w513889 A1 : ℝ)
    (e : ℕ) (w336326 : 0 < w269957) (he0 : 0 < e0) (w190810 : 1 ≤ w189078) (w822689 : 0 ≤ K1) (hA1 : 0 < A1)
    (he1 : 1 ≤ e) (w441559 : e ≤ 2) (hk : 1 ≤ k)
    (hK2 : K2 = w189078 ^ (k - 1) * 2 ^ (k - 1) / e0) (w053404 : w513889 = |w702044| / e0)
    (w167635 : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → val H z ≠ 0 →
      1 ≤ (z.2 : ℝ) ∧ |(z.1 : ℝ) - a * z.2| ≤ w269957 / 2 * z.2 ∧ v115716 z ≤ A1 * z.2 ∧
      (z.2 : ℝ) ^ 3 ≤ K1 * |(val f z : ℝ)| ^ 4 ∧
      e0 * (z.2 : ℝ) ^ (k + 1) * |(z.1 : ℝ) - a * z.2 - b| ≤
        w189078 ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) * v115716 z ^ (1 / 4 : ℝ) * |(val f z : ℝ)| +
          |w702044| * (z.2 : ℝ) ^ k)
    (w050874 : ∀ (s t w l : ℝ) (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l →
      (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
        (T.card : ℝ) ≤ w230289 * (1 + l * (w + w ^ (1 / e : ℝ))))
    (hCs : ∀ (B N : ℝ) (e : ℕ), 1 ≤ B → 1 ≤ N → B ^ 3 ≤ N → 1 ≤ e → e ≤ 2 →
      1 + B * (2 * (w269957 / 2) * B + (2 * (w269957 / 2) * B) ^ (1 / e : ℝ)) ≤ w779472 * N ^ (3 / 4 : ℝ))
    (w144644 : ∀ (B N R : ℝ) (e : ℕ), 1 ≤ B → 1 ≤ N → N ≤ B ^ 3 → B ^ 3 ≤ K1 * N ^ 4 → 0 ≤ R →
      R ^ 4 = 2 * A1 * B → 1 ≤ e → e ≤ 2 →
      1 + B * ((K2 * R * N / B ^ 2 + w513889 / B) + (K2 * R * N / B ^ 2 + w513889 / B) ^ (1 / e : ℝ)) ≤
        w056596 * N ^ (3 / 4 : ℝ))
    (N B : ℝ) (hN : 1 ≤ N) (hB : 1 ≤ B) (T : Finset (ℤ × ℤ))
    (hT : ∀ z ∈ T, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val H z ≠ 0 ∧ |(val f z : ℝ)| ≤ N ∧
      B ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * B) :
    (T.card : ℝ) ≤ max (max 1 K1) (max w230289 0 * max w779472 w056596) * N ^ (1 - 1 / 4 : ℝ) := by
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]
  have w285433 : 0 ≤ N ^ (3 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hB0 : 0 < B := by linarith
  rcases T.eq_empty_or_nonempty with rfl | ⟨z0, w333658⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (le_trans zero_le_one ((le_max_left _ _).trans (le_max_left _ _))) w285433
  have w789047 : B ^ 3 ≤ K1 * N ^ 4 := by
    obtain ⟨hs, hHs, w804405, w648258, -⟩ := hT z0 w333658
    obtain ⟨-, -, -, hV3, -⟩ := w167635 z0 hs hHs
    calc B ^ 3 ≤ (z0.2 : ℝ) ^ 3 := pow_le_pow_left₀ hB0.le w648258 3
      _ ≤ K1 * |(val f z0 : ℝ)| ^ 4 := hV3
      _ ≤ K1 * N ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) w804405 4) w822689
  have w986391 : ∀ s w : ℝ, 0 ≤ w → (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w) →
      (T.card : ℝ) ≤ max w230289 0 * (1 + B * (w + w ^ (1 / e : ℝ))) := by
    intro s w hw hzs
    refine (w050874 s B w B T hw hB fun z hz => ⟨hzs z hz, ?_⟩).trans ?_
    · obtain ⟨-, -, -, w648258, hV2⟩ := hT z hz
      rw [abs_le]
      constructor <;> linarith
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _)
        (add_nonneg zero_le_one (mul_nonneg hB0.le (add_nonneg hw (Real.rpow_nonneg hw _))))
  rcases le_or_gt (B ^ 3) N with w387345 | hlg
  · have h := w986391 0 (2 * (w269957 / 2) * B) (mul_nonneg (by positivity) hB0.le) fun z hz => by
      obtain ⟨hs, hHs, -, -, hV2⟩ := hT z hz
      obtain ⟨-, w922698, -⟩ := w167635 z hs hHs
      rw [sub_zero]
      exact w922698.trans (by nlinarith)
    calc (T.card : ℝ)
        ≤ max w230289 0 * (1 + B * (2 * (w269957 / 2) * B + (2 * (w269957 / 2) * B) ^ (1 / e : ℝ))) := h
      _ ≤ max w230289 0 * (w779472 * N ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hCs B N e hB hN w387345 he1 w441559) (le_max_right _ _)
      _ ≤ max w230289 0 * (max w779472 w056596 * N ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) w285433)
          (le_max_right _ _)
      _ ≤ max (max 1 K1) (max w230289 0 * max w779472 w056596) * N ^ (3 / 4 : ℝ) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) w285433
  · have hAB : 0 ≤ 2 * A1 * B := by positivity
    set R : ℝ := (2 * A1 * B) ^ (1 / 4 : ℝ) with hR
    have w221876 : 0 ≤ R := Real.rpow_nonneg hAB _
    have w840424 : R ^ 4 = 2 * A1 * B := by
      rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul hAB]; norm_num
    have w410233 : 0 ≤ K2 := by rw [hK2]; positivity
    have w354469 : 0 ≤ w513889 := by rw [w053404]; positivity
    have hw0 : 0 ≤ K2 * R * N / B ^ 2 + w513889 / B := by
      have : 0 ≤ N := by linarith
      positivity
    have h := w986391 b (K2 * R * N / B ^ 2 + w513889 / B) hw0 fun z hz => by
      obtain ⟨hs, hHs, w804405, w648258, hV2⟩ := hT z hz
      obtain ⟨hV1, -, w480446, -, w495259⟩ := w167635 z hs hHs
      have hV0 : 0 < (z.2 : ℝ) := by linarith
      have w809678 : 0 ≤ v115716 z := by rw [v115716]; positivity
      have w887066 : v115716 z ^ (1 / 4 : ℝ) ≤ R := by
        rw [hR]
        refine Real.rpow_le_rpow w809678 (w480446.trans ?_) (by norm_num)
        nlinarith
      have hP : 0 < e0 * (z.2 : ℝ) ^ (k + 1) := by positivity
      refine le_of_mul_le_mul_left (w495259.trans ?_) hP
      have e1 : e0 * (z.2 : ℝ) ^ (k + 1) * (K2 * R * N / B ^ 2 + w513889 / B) =
          w189078 ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) * R * N * ((z.2 : ℝ) ^ 2 / B ^ 2) +
            |w702044| * (z.2 : ℝ) ^ k * ((z.2 : ℝ) / B) := by
        rw [hK2, w053404, show (z.2 : ℝ) ^ (k + 1) = (z.2 : ℝ) ^ (k - 1) * (z.2 : ℝ) ^ 2 by
            rw [← pow_add]; congr 1; omega,
          show (z.2 : ℝ) ^ k = (z.2 : ℝ) ^ (k - 1) * (z.2 : ℝ) by
            rw [← pow_succ]; congr 1; omega, mul_pow]
        field_simp
      rw [e1]
      have hA : 0 ≤ w189078 ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) := by positivity
      have w570639 : 1 ≤ (z.2 : ℝ) ^ 2 / B ^ 2 := by
        rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ hB0.le w648258 2
      have w221249 : 1 ≤ (z.2 : ℝ) / B := by rw [one_le_div hB0]; exact w648258
      have t1 : w189078 ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) * v115716 z ^ (1 / 4 : ℝ) * |(val f z : ℝ)| ≤
          w189078 ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) * R * N * ((z.2 : ℝ) ^ 2 / B ^ 2) :=
        (mul_le_mul (mul_le_mul_of_nonneg_left w887066 hA) w804405 (abs_nonneg _) (mul_nonneg hA w221876)).trans
          (le_mul_of_one_le_right (mul_nonneg (mul_nonneg hA w221876) (by linarith)) w570639)
      have t2 : |w702044| * (z.2 : ℝ) ^ k ≤ |w702044| * (z.2 : ℝ) ^ k * ((z.2 : ℝ) / B) :=
        le_mul_of_one_le_right (by positivity) w221249
      linarith
    calc (T.card : ℝ) ≤ max w230289 0 * (1 + B * ((K2 * R * N / B ^ 2 + w513889 / B) +
          (K2 * R * N / B ^ 2 + w513889 / B) ^ (1 / e : ℝ))) := h
      _ ≤ max w230289 0 * (w056596 * N ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (w144644 B N R e hB hN hlg.le w789047 w221876 w840424 he1 w441559) (le_max_right _ _)
      _ ≤ max w230289 0 * (max w779472 w056596 * N ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) w285433)
          (le_max_right _ _)
      _ ≤ max (max 1 K1) (max w230289 0 * max w779472 w056596) * N ^ (3 / 4 : ℝ) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) w285433

end w835761

open w835761 in
theorem w603045 : w737036 := by
  intro w696288 w895632 w039027 w151888 f k a hTop ha hirr w795580 hk w098827
  have w498103 : w129736 (2 * k + 1) f := fun m hm => by
    have h := hTop.1 m hm
    simp only [wt, mul_one] at h
    exact_mod_cast h
  have w107963 : v859438 f 1 (2 * k + 1) = w558185 (2 * k + 1) f := by
    unfold v859438 w558185
    refine Finset.sum_congr (Finset.filter_congr fun m _ => ?_) fun _ _ => rfl
    simp only [wt, mul_one]
    norm_cast
  have hm' : ((w558185 (2 * k + 1) f).map (algebraMap ℚ ℝ)).rootMultiplicity a = k := by
    rw [← w107963]; exact w098827
  obtain ⟨b, w702044, w594884⟩ := w461183 f k a hk w498103 hm'
  obtain ⟨w269957, c0, e0, w336326, -, hc0, he0, hT⟩ := w039027 f 1 (2 * k + 1) a hTop one_pos ha
  have w800715 : ∀ u v : ℝ, |u - a * v| ≤ w269957 * v → c0 < v →
      e0 * v ^ (k + 1) ≤ |aeval ![u, v] ((pderiv 0)^[k] f)| := by
    intro u v h1 h2
    have h := (hT u v (by simpa using h1) h2).1
    rw [w098827] at h
    have hx : ((2 * (k : ℚ) + 1 : ℚ) : ℝ) - (k : ℝ) * ((1 : ℚ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rwa [hx, Real.rpow_natCast] at h
  obtain ⟨H, w189078, hH, w190810, hch⟩ := w696288 f (1 / (4 * k)) (by positivity)
  obtain ⟨e, he, he1, w441559⟩ : ∃ e : ℕ, (minpoly ℚ a).natDegree = e + 1 ∧ 1 ≤ e ∧ e ≤ 2 := by
    rcases w795580 with h | h
    · exact ⟨1, by rw [h], le_rfl, by norm_num⟩
    · exact ⟨2, by rw [h], by norm_num, le_rfl⟩
  obtain ⟨w230289, w050874⟩ := w151888 a e hirr he
  have hA1 : 0 < 2 + a + w269957 := by positivity
  obtain ⟨w779472, hCs⟩ := w488836 (w269957 / 2) (by positivity)
  obtain ⟨w056596, w144644⟩ := w725019 ((w189078 ^ k * 2 ^ k) ^ 4 * (2 + a + w269957) / e0 ^ 4) (2 * (2 + a + w269957))
    (w189078 ^ (k - 1) * 2 ^ (k - 1) / e0) (|w702044| / e0) (by positivity) (by positivity) (by positivity)
  have w167635 := w950986 f H k hk a b w702044 w269957 c0 e0 w189078 ha w336326 hc0 he0 w190810 w594884 w800715 hch
  have hcb : 0 ≤ 2 * |b| / w269957 := by positivity
  refine ⟨w269957 / 2, c0 + 2 * |b| / w269957, by positivity, by linarith, ?_⟩
  refine w895632 f H _ (1 / 4) (max (max 1 ((w189078 ^ k * 2 ^ k) ^ 4 * (2 + a + w269957) / e0 ^ 4))
    (max w230289 0 * max w779472 w056596)) 2 hH (by norm_num) ?_ ?_
    (w519395 f H k _ a b w702044 w269957 e0 w189078 w230289 w779472 w056596 _ _ _ _ e w336326 he0 w190810 (by positivity) hA1 he1 w441559
      hk rfl rfl w167635 w050874 hCs w144644)
  · intro z hz
    simp only [w447486, Set.mem_ofPred_eq, Rat.cast_one, Real.rpow_one] at hz
    have : (1 : ℝ) ≤ z.2 := by linarith [hz.2]
    exact_mod_cast this
  · intro z hz w387121
    obtain ⟨-, -, -, hV3, -⟩ := w167635 z hz w387121
    rw [Real.rpow_two]
    exact (w794345 (abs_nonneg _) hV3).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end w439130.v648205.w626428
