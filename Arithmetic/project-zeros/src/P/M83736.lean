module

public import P.M98452
public import P.M56510
public import P.M31588
public import P.M58282
public import P.M55761
public import P.M97700
public import P.M11483
public import P.M72929
public import P.M38156

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w874615
open w357961 w357961.w080701 w903466 w883580 w883580.Field w920300.v476373

theorem w807331 {T G e Λ d c : ℝ} (hT : 100 ≤ T) (w743664 : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T)
    (hΛ : (G / e) ^ 20 ≤ Λ) (hc0 : 0 ≤ c) (hc : c ≤ T) (w579870 : 0 ≤ d) (hd : d ≤ T) :
    1 / 5 + d * (G + G + c * (G + 2) * (2 * (G + 2) / e)) / (e ^ 2 / (8 * (G + 2)) * Λ) < 1 := by
  have w404670 : 0 < T := by linarith
  have hG : 100 ≤ G := by linarith
  have w736210 : 0 < G := by linarith
  have w689903 : e ≤ 1 := le_trans he1 (by rw [div_le_one w404670]; linarith)
  have hS : G + 2 ≤ 2 * G := by linarith
  have w382075 : d ≤ G := hd.trans w743664
  have w344235 : c ≤ G := hc.trans w743664
  have w821411 : d * (G + G + c * (G + 2) * (2 * (G + 2) / e)) ≤ 10 * G ^ 4 / e := by
    have hA : 0 ≤ 2 * (G + 2) / e := div_nonneg (by linarith) he.le
    have hB : 2 * (G + 2) / e ≤ 4 * G / e := div_le_div_of_nonneg_right (by linarith) he.le
    have hC : c * (G + 2) ≤ G * (2 * G) := mul_le_mul w344235 hS (by linarith) w736210.le
    have hD : c * (G + 2) * (2 * (G + 2) / e) ≤ G * (2 * G) * (4 * G / e) :=
      mul_le_mul hC hB hA (mul_nonneg w736210.le (by linarith))
    have hE : 0 ≤ G + G + c * (G + 2) * (2 * (G + 2) / e) :=
      add_nonneg (by linarith) (mul_nonneg (mul_nonneg hc0 (by linarith)) hA)
    have h2 : 2 * G ^ 2 ≤ 2 * G ^ 4 / e := by
      rw [le_div_iff₀ he]
      have h1 : G ^ 2 * e ≤ G ^ 2 * 1 := mul_le_mul_of_nonneg_left w689903 (sq_nonneg G)
      have h3 : G ^ 2 ≤ G ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    calc d * (G + G + c * (G + 2) * (2 * (G + 2) / e)) ≤ G * (G + G + G * (2 * G) * (4 * G / e)) :=
          mul_le_mul w382075 (by linarith) hE w736210.le
      _ = 2 * G ^ 2 + 8 * (G ^ 4 / e) := by ring
      _ ≤ 2 * G ^ 4 / e + 8 * (G ^ 4 / e) := by linarith
      _ = 10 * G ^ 4 / e := by ring
  have w462571 : e ^ 2 / (16 * G) * (G / e) ^ 20 = G ^ 19 / (16 * e ^ 18) := by
    have he0 : e ≠ 0 := he.ne'
    have w815772 : G ≠ 0 := w736210.ne'
    field_simp
  have hK1 : e ^ 2 / (16 * G) ≤ e ^ 2 / (8 * (G + 2)) :=
    div_le_div_of_nonneg_left (sq_nonneg e) (by linarith) (by linarith)
  have w115381 : G ^ 19 / (16 * e ^ 18) ≤ e ^ 2 / (8 * (G + 2)) * Λ := by
    calc G ^ 19 / (16 * e ^ 18) = e ^ 2 / (16 * G) * (G / e) ^ 20 := w462571.symm
      _ ≤ e ^ 2 / (8 * (G + 2)) * (G / e) ^ 20 := mul_le_mul_of_nonneg_right hK1 (by positivity)
      _ ≤ e ^ 2 / (8 * (G + 2)) * Λ := mul_le_mul_of_nonneg_left hΛ (div_nonneg (sq_nonneg e) (by linarith))
  have key : 2 * (10 * G ^ 4 / e) ≤ G ^ 19 / (16 * e ^ 18) := by
    have hq : 2 * (10 * G ^ 4 / e) = 20 * G ^ 4 / e := by ring
    rw [hq, div_le_div_iff₀ he (mul_pos (by norm_num) (pow_pos he 18))]
    have h1 : e ^ 17 ≤ 1 := pow_le_one₀ he.le w689903
    have h2 : (320 : ℝ) ≤ G ^ 15 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hG 15)
    have h3 : 320 * e ^ 17 ≤ G ^ 15 := by nlinarith [pow_nonneg he.le 17]
    calc 20 * G ^ 4 * (16 * e ^ 18) = (320 * e ^ 17) * (G ^ 4 * e) := by ring
      _ ≤ G ^ 15 * (G ^ 4 * e) := mul_le_mul_of_nonneg_right h3 (mul_nonneg (pow_nonneg w736210.le 4) he.le)
      _ = G ^ 19 * e := by ring
  have w348293 : 0 < e ^ 2 / (8 * (G + 2)) * Λ :=
    lt_of_lt_of_le (div_pos (pow_pos w736210 19) (mul_pos (by norm_num) (pow_pos he 18))) w115381
  have w762077 : d * (G + G + c * (G + 2) * (2 * (G + 2) / e)) / (e ^ 2 / (8 * (G + 2)) * Λ) ≤ 1 / 2 := by
    rw [div_le_iff₀ w348293]
    linarith
  linarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L} {sc : w816080} {c : ℕ} {B : ℝ}
  (R : v476373 w sc c B)

theorem w389633 {m m' q q' : ℕ} [NeZero q] [NeZero q'] {a a' : w354910 L} (hc : 1 ≤ c) (ha : w733139 w sc c B m a)
    (ha' : w733139 w sc c B m' a') (hq : w668408 w sc m q) (hq' : w668408 w sc m' q') {X : w131897 → w778835 w.D q}
    {X' : w131897 → w778835 w.D q'} (hX : w369767 X) (hX' : w369767 X') :
    -(sc.e * sc.T ^ 2) ≤ w530770 (R.w293067 a q X) (R.w293067 a' q' X') := by
  have hT := sc.w487912
  have w743664 := sc.w935568
  have he := sc.w126749
  have he1 := sc.w174030
  have w404670 : 0 < sc.T := by linarith
  have w490110 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ w404670 (by norm_num)]; linarith)
  obtain ⟨w251034, hIn, -⟩ := w774467.v075138 ha
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.w284840 w251034
  have hxa := R.approx X ha hq hX
  have w322756 := R.approx X' ha' hq' hX'
  have hM := w422878.w154751 R hc ha ha' hq hq' hX hX'
  have w531659 := w807331 hT w743664 he he1 sc.w659948 (by linarith [w.v598649.le, w.w284840]) w251034
    (by positivity) hd
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 2)) := div_pos (pow_pos he 2) (by linarith)
  have key := w.w083655 hxa w322756 he hS1 hS1 hK0 sc.ω hIn hM w531659
  have w376869 : √(8 * (sc.G + 2) * (sc.e ^ 2 / (8 * (sc.G + 2)))) = sc.e := by
    have w496678 : 8 * (sc.G + 2) ≠ 0 := by linarith
    rw [show 8 * (sc.G + 2) * (sc.e ^ 2 / (8 * (sc.G + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ w496678]]
    exact Real.sqrt_sq he.le
  rw [w376869] at key
  have hx0 : 0 ≤ w225675 (R.w293067 a q X) := w603083 _
  have w961844 : 0 ≤ w225675 (R.w293067 a' q' X') := w603083 _
  have w254762 : w225675 (R.w293067 a q X) ≤ sc.T := w761908.w283708 R hc ha hq hX
  have w977229 : w225675 (R.w293067 a' q' X') ≤ sc.T := w761908.w283708 R hc ha' hq' hX'
  have hu0 : 0 ≤ sc.e / sc.T ^ 2 := div_nonneg he.le (sq_nonneg _)
  have hu : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he.le (by nlinarith)
  set r := √((w225675 (R.w293067 a q X) + sc.e) ^ 2 + (w225675 (R.w293067 a' q' X') + sc.e) ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have w367731 : r ^ 2 = (w225675 (R.w293067 a q X) + sc.e) ^ 2 + (w225675 (R.w293067 a' q' X') + sc.e) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have w287887 : r ≤ 2 * sc.T := by
    rw [hr, show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : (w225675 (R.w293067 a q X) + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : (w225675 (R.w293067 a' q' X') + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith
  have hD : (2 * sc.e + r + 2 * (sc.e / sc.T ^ 2 + sc.e / sc.T ^ 2 + 4 * sc.e) + sc.e) ^ 2 ≤
      (r + 15 * sc.e) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have w354342 : (r + 15 * sc.e) ^ 2 = r ^ 2 + 30 * (r * sc.e) + 225 * (sc.e * sc.e) := by ring
  have w199058 : r ^ 2 = w225675 (R.w293067 a q X) ^ 2 + 2 * (w225675 (R.w293067 a q X) * sc.e) + w225675 (R.w293067 a' q' X') ^ 2 +
      2 * (w225675 (R.w293067 a' q' X') * sc.e) + 2 * (sc.e * sc.e) := by rw [w367731]; ring
  have h1 : w225675 (R.w293067 a q X) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right w254762 he.le
  have w860464 : w225675 (R.w293067 a' q' X') * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right w977229 he.le
  have h2 : r * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right w287887 he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right w490110 he.le
  have h4 : 100 * (sc.T * sc.e) ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show 100 * sc.T ≤ sc.T ^ 2 by nlinarith) he.le
    linarith
  have h5 : sc.e ≤ sc.T * sc.e := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ sc.T by linarith) he.le
    linarith
  linarith only [key, hD, w354342, w199058, h1, w860464, h2, h3, h4, h5, he]

theorem w817524 {m q : ℕ} [NeZero q] {a : w354910 L} (hc : 1 ≤ c) (ha : w733139 w sc c B m a) (hq : w668408 w sc m q)
    {X : w131897 → w778835 w.D q} (hX : w369767 X) {Δ : Type} [Fintype Δ] {Z : w131897 → Δ} (w512847 : Loc Z)
    (hH : H Z ≤ sc.T ^ 2) :
    -(sc.e * sc.T ^ 2) ≤ w530770 (R.w293067 a q X) (w851296 w.W Z) := by
  have hT := sc.w487912
  have w743664 := sc.w935568
  have he := sc.w126749
  have he1 := sc.w174030
  have w404670 : 0 < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w490110 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ w404670 (by norm_num)]; linarith)
  have w689903 : sc.e ≤ 1 := by linarith
  obtain ⟨w251034, hIn, -⟩ := w774467.v075138 ha
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.w284840 w251034
  have hxa := R.approx X ha hq hX
  have hFa := w883580.Field.v690086.w443747 w w512847 w857782 he w689903 hH
  have hM := w383325.w204845 R hc ha hq hX w512847
  have w513716 : 0 ≤ 10 * sc.T ^ 2 / sc.e := by positivity
  have w531659 := w883580.Field.v690086.w144253.w778542 (S := sc.G + 10 * sc.T ^ 2 / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) hT w743664 he he1 sc.w659948 w513716 le_rfl
    w404670.le le_rfl (by linarith [w.v598649.le, w.w284840]) w251034 (by positivity) hd rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T ^ 2 / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) := div_pos (pow_pos he 2) (by linarith)
  have key := w.w083655 hxa hFa he hS1 hS2 hK0 sc.ω hIn hM w531659
  have w376869 : √(8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)))) =
      sc.e := by
    have w496678 : 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) ≠ 0 := by linarith
    rw [show 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) =
      sc.e ^ 2 by rw [← mul_div_assoc, mul_div_cancel_left₀ _ w496678]]
    exact Real.sqrt_sq he.le
  have w392273 : w225675 (w851296 w.W Z) ^ 2 = H Z := w761826 w512847
  rw [w376869, w392273] at key
  have w152520 : 0 ≤ H Z := by rw [← w392273]; positivity
  have hx0 : 0 ≤ w225675 (R.w293067 a q X) := w603083 _
  have w254762 : w225675 (R.w293067 a q X) ≤ sc.T := w761908.w283708 R hc ha hq hX
  have hu0 : 0 ≤ sc.e / sc.T ^ 2 := div_nonneg he.le (sq_nonneg _)
  have hu : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he.le (by nlinarith)
  set r := √((w225675 (R.w293067 a q X) + sc.e) ^ 2 + H Z) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have w367731 : r ^ 2 = (w225675 (R.w293067 a q X) + sc.e) ^ 2 + H Z := Real.sq_sqrt (by positivity)
  have w287887 : r ≤ 2 * sc.T := by
    rw [hr, show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : (w225675 (R.w293067 a q X) + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith
  have hD : (sc.e + r + 2 * (sc.e / sc.T ^ 2 + sc.e + 4 * sc.e) + sc.e) ^ 2 ≤ (r + 14 * sc.e) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have w354342 : (r + 14 * sc.e) ^ 2 = r ^ 2 + 28 * (r * sc.e) + 196 * (sc.e * sc.e) := by ring
  have w199058 : r ^ 2 = w225675 (R.w293067 a q X) ^ 2 + 2 * (w225675 (R.w293067 a q X) * sc.e) + sc.e * sc.e + H Z := by
    rw [w367731]; ring
  have h1 : w225675 (R.w293067 a q X) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right w254762 he.le
  have h2 : r * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right w287887 he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right w490110 he.le
  have h4 : 100 * (sc.T * sc.e) ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show 100 * sc.T ≤ sc.T ^ 2 by nlinarith) he.le
    linarith
  have h5 : sc.e ≤ sc.T * sc.e := by
    have := mul_le_mul_of_nonneg_right w857782 he.le
    linarith
  linarith only [key, hD, w354342, w199058, h1, h2, h3, h4, h5, he]

theorem w390090 {m q : ℕ} [NeZero q] {a : w354910 L} (hc : 1 ≤ c) (ha : w733139 w sc c B m a) (hq : w668408 w sc m q)
    {X : w131897 → w778835 w.D q} (hX : w369767 X) (w760178 : w036615) (hB : w225675 (w760178.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -w850857 m a - sc.e * sc.T ^ 2 ≤ w530770 (R.w293067 a q X) (w760178.v480196 w.W) := by
  have hT := sc.w487912
  have w743664 := sc.w935568
  have he := sc.w126749
  have he1 := sc.w174030
  have w404670 : 0 < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w490110 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ w404670 (by norm_num)]; linarith)
  have w689903 : sc.e ≤ 1 := by linarith
  obtain ⟨w251034, hIn, -⟩ := w774467.v075138 ha
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.w284840 w251034
  have hnn : w225675 (w760178.v480196 w.W) = w225675 (w760178.top w.W) := (w098175 (w036615.w224517 (W := w.W) w760178)).1
  have w595136 : 0 ≤ w225675 (w760178.v480196 w.W) := w603083 _
  have hN : w225675 (w760178.v480196 w.W) ≤ sc.T := by
    rw [hnn]
    have h0 := w603083 (w760178.top w.W)
    nlinarith
  have hxa := R.approx X ha hq hX
  have hFa := w883580.Field.v690086.w504969 w w760178 w857782 he w689903 hN
  have hM := w945965.w810628 R hc ha hq hX w760178
  have w513716 : 0 ≤ 10 * sc.T ^ 2 / sc.e := by positivity
  have w531659 := w883580.Field.v690086.w144253.w778542 (S := sc.G + 10 * sc.T ^ 2 / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) hT w743664 he he1 sc.w659948 w513716 le_rfl
    w404670.le le_rfl (by linarith [w.v598649.le, w.w284840]) w251034 (by positivity) hd rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T ^ 2 / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) := div_pos (pow_pos he 2) (by linarith)
  have key := w.w083655 hxa hFa he hS1 hS2 hK0 sc.ω hIn hM w531659
  have w376869 : √(8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)))) =
      sc.e := by
    have w496678 : 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) ≠ 0 := by linarith
    rw [show 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) =
      sc.e ^ 2 by rw [← mul_div_assoc, mul_div_cancel_left₀ _ w496678]]
    exact Real.sqrt_sq he.le
  rw [w376869] at key
  have w646646 : 0 ≤ w850857 m a := by
    unfold w850857 w604244
    refine Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun k _ =>
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
  have w901280 : sc.ω.S.Nonempty := by
    obtain ⟨P, hP, -⟩ := v052466.w953472.exists sc.ω hM (by norm_num)
    exact ⟨P, hP⟩
  have w625586 : w850857 m a ≤ sc.T ^ 2 / 4 := w298759.w031229 ha w901280
  have hx0 : 0 ≤ w225675 (R.w293067 a q X) := w603083 _
  have w254762 : w225675 (R.w293067 a q X) ≤ sc.T := w761908.w283708 R hc ha hq hX
  have hu0 : 0 ≤ sc.e / sc.T ^ 2 := div_nonneg he.le (sq_nonneg _)
  have hu : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he.le (by nlinarith)
  set s := √((w225675 (R.w293067 a q X) + sc.e) ^ 2 + w225675 (w760178.v480196 w.W) ^ 2 + 2 * w850857 m a) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have w344415 : s ^ 2 = (w225675 (R.w293067 a q X) + sc.e) ^ 2 + w225675 (w760178.v480196 w.W) ^ 2 + 2 * w850857 m a :=
    Real.sq_sqrt (by positivity)
  have w941848 : s ≤ 2 * sc.T := by
    rw [hs, show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : (w225675 (R.w293067 a q X) + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : w225675 (w760178.v480196 w.W) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ w595136 hN 2
    nlinarith
  have hD : (sc.e + s + 2 * (sc.e / sc.T ^ 2 + sc.e + 4 * sc.e) + sc.e) ^ 2 ≤ (s + 14 * sc.e) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have w354342 : (s + 14 * sc.e) ^ 2 = s ^ 2 + 28 * (s * sc.e) + 196 * (sc.e * sc.e) := by ring
  have w088121 : s ^ 2 = w225675 (R.w293067 a q X) ^ 2 + 2 * (w225675 (R.w293067 a q X) * sc.e) + sc.e * sc.e +
      w225675 (w760178.v480196 w.W) ^ 2 + 2 * w850857 m a := by rw [w344415]; ring
  have h1 : w225675 (R.w293067 a q X) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right w254762 he.le
  have h2 : s * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right w941848 he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right w490110 he.le
  have h4 : 100 * (sc.T * sc.e) ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show 100 * sc.T ≤ sc.T ^ 2 by nlinarith) he.le
    linarith
  have h5 : sc.e ≤ sc.T * sc.e := by
    have := mul_le_mul_of_nonneg_right w857782 he.le
    linarith
  linarith only [key, hD, w354342, w088121, h1, h2, h3, h4, h5, he]

end w920300.v476373.w874615
