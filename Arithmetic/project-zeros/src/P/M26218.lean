module

public import P.M26907
public import P.M39691
public import P.M33625
public import P.M01431
public import P.M62235
public import P.M11702

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w092518

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem v758983 (hH : w883580.Field.v690086.w416668 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∀ p ∈ R.w002556, ∀ (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'), R.w903134 X w698149 → ∀ bi : Fin w231743.I × Fin R.v958648,
      haveI := w231743.w107780;
      -(w231743.I * w231743.a₀ * w231743.x ^ (-8 : ℝ) / (2 * (Fintype.card R.w558414 : ℝ))) ≤
        (R.w120706 p.1).b (R.ℛ.w293067 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S (.inr bi)))) w231743.q (X (.inr bi)))
          ((R.w120706 p.1).v885041 (R.w378991 X w698149)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := w497097.v075138 (L := L) β₀ A a K₀ Q cH
  obtain ⟨w609179, w617340⟩ := w560429.v761929 (L := L) β₀ A a K₀ Q cH
  obtain ⟨w809109, hL⟩ := w541013.w712043 hH 3 3
  refine ⟨max (max cF w609179) w809109, fun w402844 hc w908345 w066321 c B => ?_⟩
  obtain ⟨w943003, w983202⟩ := hF w402844 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc) w908345 w066321 c B
  obtain ⟨w443319, w287540⟩ := w617340 w402844 (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc) w908345 w066321 c B
  refine ⟨max (max w943003 w443319) 1, fun w231743 R hx p hp X w698149 w073787 bi => ?_⟩
  haveI := w231743.w107780
  have hx1 : (1 : ℝ) ≤ w231743.x := le_trans (le_max_right _ _) hx
  have hx0 : max w943003 w443319 ≤ w231743.x := le_trans (le_max_left _ _) hx
  obtain ⟨w332825, w480175, -, -, -, -, -, w085455, -, -, -, -⟩ := w983202 w231743 R (le_trans (le_max_left _ _) hx0)
  obtain ⟨w760459, -, -, -, -, -, w104130, -⟩ := w287540 w231743 R (le_trans (le_max_right _ _) hx0) p
  have w617340 := w760459 X w698149 w073787
  set E : w541013 L := R.L' p with hE
  have w034648 : E.v364617 w402844 := R.w487660 p.1 p.2
  have hP : E.P = Q := (Finset.mem_filter.mp hp).2
  have w146387 : (1 : ℝ) ≤ Q := by exact_mod_cast R.w325845.one_lt.le
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) R.w472339
  have hh : 0 ≤ w231743.h := le_trans (pow_nonneg (by linarith [R.w472339]) _) R.w723118
  have ha₀ : 0 ≤ w231743.a₀ := by unfold w177254.a₀; exact mul_nonneg hh (by linarith)
  have w132343 : ∀ (b : Fin w231743.I) τ u, ∑ i ∈ Finset.range (E.w646443 + 1), ∑ k : {k : R.w558414 // R.w600635 k = b},
      R.S k.1 (E.w196953 ^ i * τ) (u + i * Real.log E.P) ≤ (w231743.w246276 : ℝ) / 2 := by
    intro b τ u
    have := w480175 p b τ u
    simpa only [w317590.w173056 R.w600635 b] using this
  have w598843 : (0 : ℝ) ≤ w231743.w246276 / 2 := by positivity
  have w858944 : ∀ τ j, E.flat w231743.a₀ (R.S (.inr bi)) τ j ≤ w231743.w246276 := fun τ j => by
    have h1 : (E.flat w231743.a₀ (R.S (.inr bi)) τ j : ℝ) ≤ w231743.w246276 / 2 :=
      w317590.w276304 (w332825 p (R.w600635 (.inr bi))) w598843 (w132343 (R.w600635 (.inr bi))) ⟨.inr bi, rfl⟩ τ j
    have h2 : (E.flat w231743.a₀ (R.S (.inr bi)) τ j : ℝ) ≤ w231743.w246276 := by
      linarith [show (0 : ℝ) ≤ w231743.w246276 from Nat.cast_nonneg _]
    exact_mod_cast h2
  obtain ⟨hm1, w677183, -, -, -, -, -, w223311, -⟩ := id w617340
  have w363919 : E.w323743 w231743.w246276 (E.v500975 (E.flat w231743.a₀ (R.S (.inr bi)))) w231743.q :=
    ⟨hm1, by exact_mod_cast le_trans w677183 R.w941426, w677183, w541013.w481474.w680212 E w858944, w223311⟩
  have w591385 : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.w639599.two_le
  have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have w562232 : 2 * (R.q₀ : ℝ) ^ 3 * w231743.x ^ 2 ≤ E.Z := by
    have h1 : 2 * (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := by
      calc 2 * (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) * (R.q₀ : ℝ) ^ 3 := by gcongr
        _ = (R.q₀ : ℝ) ^ (3 + 1) := by ring
        _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
          pow_le_pow_right₀ (by linarith) (by omega)
    have h2 : w231743.x ^ 2 ≤ w231743.x ^ (4 * (a + 30)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith [R.w128842])
    have h3 := R.w357577
    calc 2 * (R.q₀ : ℝ) ^ 3 * w231743.x ^ 2
        ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * w231743.x ^ (4 * (a + 30)) := by
          gcongr
      _ ≤ E.Z := h3
  have hβ : E.g.β = w231743.h * w231743.x / (R.q₀ : ℝ) ^ 3 := by rw [← R.β_eq]; exact R.w174129 p.1 p.2
  have w505035 : 0 ≤ w231743.w182585 := by unfold w177254.w182585; positivity
  have w262277 : w231743.w182585 ≤ (E.A : ℝ) := by
    unfold w541013.A
    rw [Real.coe_toNNReal _ (by rw [hβ]; positivity)]
    unfold w177254.w182585 w177254.a₀
    rw [hβ]
    have hq3 : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hq3]
    have := mul_le_mul_of_nonneg_left w562232 (mul_nonneg hh (by linarith : (0 : ℝ) ≤ w231743.x))
    nlinarith [this]
  have hdvd : E.P ^ R.r' ∣ R.q' := by
    rw [hP]; unfold w497097.q'; exact Dvd.intro _ rfl
  have w449104 : (R.r' : ℝ) ≤ E.Z ^ 3 := by
    have hS := (w085455 p hp).2.1
    rw [hP] at hS
    have w053036 : 1 ≤ E.Υ ^ 4 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne _))
    have hQq : (Q : ℝ) ^ R.r' ≤ w231743.q := by
      have : Q ^ R.r' ≤ w231743.q := le_trans (Nat.le_mul_of_pos_right _ w053036) hS
      exact_mod_cast this
    have w119461 : 1 ≤ Real.log Q := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      have : (5 : ℝ) ≤ Q := by exact_mod_cast R.w201351
      linarith
    have hr : (R.r' : ℝ) ≤ 2 * w231743.x ^ 2 := by
      have h1 : (R.r' : ℝ) * Real.log Q ≤ Real.log w231743.q := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hQq
      have h2 := w231743.w141350
      nlinarith [Nat.cast_nonneg (α := ℝ) R.r']
    have h4 : 2 * w231743.x ^ 2 ≤ E.Z := by
      have h := one_le_pow₀ (n := 3) (by linarith : (1 : ℝ) ≤ R.q₀)
      nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg w231743.x)]
    calc (R.r' : ℝ) ≤ E.Z := le_trans hr h4
      _ ≤ E.Z ^ 3 := le_self_pow₀ w081952 (by norm_num)
  have w549564 := (hL E (w034648.mono (le_trans (le_max_right _ _) hc)) R.w600635 w231743.w246276 w231743.q R.q' X w698149 (w760459 X w698149 w073787)
    R.r' w231743.w182585 w505035 w262277 hdvd w449104 (E.v500975 (E.flat w231743.a₀ (R.S (.inr bi)))) (.inr bi) w363919).2
  have w392273 : E.w343060 R.w600635 (E.P ^ R.r') X w698149 = R.w367924 X w698149 := by rw [hP]; rfl
  rw [w392273] at w549564
  have w713276 : (0 : ℝ) < (Fintype.card R.w558414 : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨.inr bi⟩)
  have w019127 : (0 : ℝ) < E.Z := by linarith
  have w395714 : (w231743.w246276 : ℝ) ≤ E.Z := (id w617340).2.1
  have w497236 : w231743.w226739 p.1 ≤ E.Z * w231743.a₀ := by
    unfold w177254.w226739
    have hPQ : ((p.1.1.P : ℕ) : ℝ) = Q := by exact_mod_cast hP
    rw [hPQ, div_le_iff₀ (by linarith)]
    calc (w231743.w246276 : ℝ) * w231743.a₀ ≤ E.Z * w231743.a₀ := mul_le_mul_of_nonneg_right w395714 ha₀
      _ ≤ E.Z * w231743.a₀ * Q := le_mul_of_one_le_right (mul_nonneg w019127.le ha₀) w146387
  have w418287 : 0 ≤ w231743.x ^ (-8 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hI : (1 : ℝ) ≤ w231743.I := by exact_mod_cast R.I_pos
  have w032394 : E.g.β * (E.Z ^ 3)⁻¹ ≤ w231743.I * w231743.a₀ * w231743.x ^ (-8 : ℝ) / (2 * (Fintype.card R.w558414 : ℝ)) := by
    have w456038 : E.g.β * (E.Z ^ 2)⁻¹ ≤ w231743.w226739 p.1 * w231743.x ^ (-8 : ℝ) / 2 / (Fintype.card R.w558414 : ℝ) := by
      rw [le_div_iff₀ w713276]; linarith [w104130]
    have w475049 : E.g.β * (E.Z ^ 3)⁻¹ = E.g.β * (E.Z ^ 2)⁻¹ / E.Z := by ring
    have w824431 : w231743.w226739 p.1 / E.Z ≤ w231743.I * w231743.a₀ := by
      rw [div_le_iff₀ w019127]
      nlinarith [le_mul_of_one_le_left ha₀ hI, mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ha₀ hI) w019127.le]
    have w353047 : 0 ≤ w231743.x ^ (-8 : ℝ) / (2 * (Fintype.card R.w558414 : ℝ)) := by positivity
    calc E.g.β * (E.Z ^ 3)⁻¹ = E.g.β * (E.Z ^ 2)⁻¹ / E.Z := w475049
      _ ≤ w231743.w226739 p.1 * w231743.x ^ (-8 : ℝ) / 2 / (Fintype.card R.w558414 : ℝ) / E.Z := div_le_div_of_nonneg_right w456038 w019127.le
      _ = w231743.w226739 p.1 / E.Z * (w231743.x ^ (-8 : ℝ) / (2 * (Fintype.card R.w558414 : ℝ))) := by ring
      _ ≤ w231743.I * w231743.a₀ * (w231743.x ^ (-8 : ℝ) / (2 * (Fintype.card R.w558414 : ℝ))) := mul_le_mul_of_nonneg_right w824431 w353047
      _ = w231743.I * w231743.a₀ * w231743.x ^ (-8 : ℝ) / (2 * (Fintype.card R.w558414 : ℝ)) := by ring
  have hR : E.S = R.w120706 p.1 := rfl
  have hℛ : E.ℛ = R.ℛ := rfl
  rw [hR, hℛ] at w549564
  exact le_trans (neg_le_neg w032394) w549564

end w920300.w092518

end
