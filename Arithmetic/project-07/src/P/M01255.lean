module
public import P.M26707

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428.w106244
open MvPolynomial
open scoped Polynomial

theorem v108763 {f H G : w260135} {cs : ℚ} {C0 w171972 a κ c1 e1 w784294 w364621 w279962 N B : ℝ}
    (w819175 : 1 ≤ C0) (hκ : 0 < κ) (w372949 : κ < a / 2) (hc1 : 1 ≤ c1) (he1 : 0 < e1) (w221389 : 0 ≤ w171972)
    (hcs : cs ≠ 0) (w351557 : 0 < w364621) (w900134 : w784294 ≤ a / 2) (w021656 : w784294 ≤ 1 / (2 * (a + κ)))
    (w586522 : w784294 ≤ 1 / 2)
    (w436837 : ∀ z, val H z ≠ 0 → ∀ i j : ℕ, |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
      (C0 * v115716 z ^ (1 / 60 : ℝ)) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i *
        (1 + |(z.1 : ℝ)|) ^ j * |(val f z : ℝ)|)
    (w857782 : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (8 / 3 : ℝ) ≤ |aeval ![u, v] ((pderiv 0)^[2] f)|)
    (w944431 : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (2 : ℝ) ≤ |aeval ![u, v] ((pderiv 1)^[2] f)|)
    (w633129 : ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
      (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[2] g).eval t|) →
      (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) →
      (T.card : ℝ) ≤ w171972 * (1 + (N / L) ^ (1 / 2 : ℝ)))
    (hfv : pderiv 1 f = C cs * G)
    (hW : ∀ Y : ℝ, w279962 ≤ Y → ∀ z : Fin 3 → ℤ × ℤ, (Function.Injective fun i => (z i).1) →
      (∀ i j, ((z i).1 : ℝ) - (z j).1 ≤ w364621 * Y ^ (1 / 6 : ℝ)) →
      (∀ i, w784294 * Y ≤ (z i).1 ∧ w784294 * (z i).1 ≤ Y ∧ w784294 * Y ^ (3 / 2 : ℝ) ≤ (z i).2 ∧
        w784294 * (z i).2 ≤ Y ^ (3 / 2 : ℝ)) →
      ∃ i, Y ^ (9 / 4 : ℝ) < |(val G (z i) : ℝ)|)
    (hN : 1 ≤ N) (hB : 1 ≤ B) (T : Finset (ℤ × ℤ))
    (hT : ∀ z ∈ T, (|(z.1 : ℝ) - a * (z.2 : ℝ) ^ (2 / 3 : ℝ)| ≤
        κ * (z.2 : ℝ) ^ (2 / 3 : ℝ) ∧ c1 < z.2) ∧
      val H z ≠ 0 ∧ |(val f z : ℝ)| ≤ N ∧ B ≤ z.2 ∧ z.2 ≤ 2 * B) :
    (T.card : ℝ) ≤ w171972 * (1 + (1 / e1) ^ (1 / 2 : ℝ)) *
      (2 * (a + κ) * max (max w279962 1)
          ((C0 * (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * (1 + 2 * (a + κ)) / |(cs : ℝ)|) ^ 8) +
        2 * (2 * (a + κ) / w364621 + 1) *
          (4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1) ^ (10 / 11 : ℝ)) *
      N ^ (10 / 11 : ℝ) := by
  classical
  set w261321 := C0 * (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * (1 + 2 * (a + κ)) / |(cs : ℝ)| with hKG
  set w366207 := max (max w279962 1) (w261321 ^ 8) with w239591
  set w564480 := 4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) with w053812
  set w871030 := w171972 * (1 + (1 / e1) ^ (1 / 2 : ℝ)) with hKf
  have ha : 0 < a := by linarith
  have hB0 : 0 ≤ B := by linarith
  have w595136 : 0 ≤ N := by linarith
  set Y := B ^ (2 / 3 : ℝ) with w850221
  have w722820 : 1 ≤ Y := Real.one_le_rpow hB (by norm_num)
  have w597482 : 0 < Y := by linarith
  have w166854 : B = Y ^ (3 / 2 : ℝ) := by rw [w850221, ← Real.rpow_mul hB0]; norm_num
  have w881476 : Y ≤ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le hB (by norm_num : (2 / 3 : ℝ) ≤ 1)
  clear_value w261321 w366207 w564480 w871030 Y
  have w167635 : ∀ z ∈ T, a / 2 * Y ≤ z.1 ∧ (z.1 : ℝ) ≤ 2 * (a + κ) * Y := fun z hz =>
    w929607 hκ w372949 w722820 (hT z hz).1.1 (by rw [← w166854]; exact (hT z hz).2.2.2.1)
      (by rw [← w166854]; exact (hT z hz).2.2.2.2)
  have w646646 : 0 ≤ 2 * (a + κ) * Y := by positivity
  have hU : ((T.image Prod.fst).card : ℝ) ≤ 2 * (a + κ) * Y := by
    apply w934671 _ _ w646646
    intro u hu
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hu
    have h := w167635 z hz
    refine ⟨?_, h.2⟩
    have h0 : (0 : ℝ) < z.1 := lt_of_lt_of_le (by positivity) h.1
    have w918091 : (0 : ℤ) < z.1 := by exact_mod_cast h0
    omega
  have w423081 : ∀ u₀, ((T.filter (fun z => z.1 = u₀)).card : ℝ) ≤
      w171972 * (1 + (N / (e1 * B ^ 2)) ^ (1 / 2 : ℝ)) := fun u₀ =>
    w689548 hκ w372949 he1 hB w595136 w633129 w944431 T
      (fun z hz => ⟨(hT z hz).1.1, (hT z hz).1.2, (hT z hz).2.2.1, (hT z hz).2.2.2.1⟩) u₀
  have w446516 := w879449 T _ w423081
  have w294337 : 0 ≤ w871030 := by rw [hKf]; positivity
  have w412755 : 0 ≤ w564480 := by rw [w053812]; positivity
  have w291740 : 1 ≤ N ^ (10 / 11 : ℝ) := Real.one_le_rpow hN (by norm_num)
  have w327190 : 1 ≤ w366207 := by rw [w239591]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hS0 : 0 ≤ 2 * (2 * (a + κ) / w364621 + 1) * (w564480 / e1) ^ (10 / 11 : ℝ) := by positivity
  by_cases hA : Y ^ (11 / 10 : ℝ) ≤ N
  · have w212592 : Y ≤ N ^ (10 / 11 : ℝ) := by
      calc Y = (Y ^ (11 / 10 : ℝ)) ^ (10 / 11 : ℝ) := by rw [← Real.rpow_mul w597482.le]; norm_num
        _ ≤ N ^ (10 / 11 : ℝ) := Real.rpow_le_rpow (by positivity) hA (by norm_num)
    have hsq : (N / (e1 * B ^ 2)) ^ (1 / 2 : ℝ) = (1 / e1) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) / B := by
      rw [show N / (e1 * B ^ 2) = (1 / e1) * N / B ^ 2 by field_simp,
        Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) w595136]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB0]; norm_num
    have w977129 : N ^ (1 / 2 : ℝ) ≤ N ^ (10 / 11 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    have hYB' : Y / B ≤ 1 := div_le_one_of_le₀ w881476 hB0
    rw [hsq] at w446516
    calc (T.card : ℝ) ≤ _ := w446516
      _ ≤ (2 * (a + κ) * Y) * (w171972 * (1 + (1 / e1) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) / B)) := by
          gcongr
      _ = 2 * (a + κ) * w171972 * (Y + (1 / e1) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) * (Y / B)) := by ring
      _ ≤ 2 * (a + κ) * w171972 *
          (N ^ (10 / 11 : ℝ) + (1 / e1) ^ (1 / 2 : ℝ) * N ^ (10 / 11 : ℝ) * 1) := by
          gcongr
      _ = 2 * (a + κ) * w871030 * N ^ (10 / 11 : ℝ) := by rw [hKf]; ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith only [mul_le_mul_of_nonneg_left w327190 (by positivity : 0 ≤ 2 * (a + κ) * w871030),
            mul_nonneg w294337 hS0]
  · rw [not_le] at hA
    have hNB : N ≤ B ^ 2 := by
      have h1 : Y ^ (11 / 10 : ℝ) ≤ Y ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le w722820 (by norm_num)
      rw [← w166854] at h1
      linarith only [hA, h1, mul_le_mul_of_nonneg_left hB hB0]
    have hq : N / (e1 * B ^ 2) ≤ 1 / e1 := by
      rw [div_le_div_iff₀ (by positivity) he1]
      linarith only [mul_le_mul_of_nonneg_right hNB he1.le]
    have hq' := Real.rpow_le_rpow (by positivity) hq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have w853155 : w171972 * (1 + (N / (e1 * B ^ 2)) ^ (1 / 2 : ℝ)) ≤ w871030 := by
      rw [hKf]
      exact mul_le_mul_of_nonneg_left (by linarith) w221389
    have w475648 : (T.card : ℝ) ≤ ((T.image Prod.fst).card : ℝ) * w871030 :=
      w446516.trans (mul_le_mul_of_nonneg_left w853155 (Nat.cast_nonneg _))
    by_cases w619423 : w366207 ≤ Y
    · rcases T.eq_empty_or_nonempty with w706548 | ⟨z0, w333658⟩
      · rw [w706548, Finset.card_empty, Nat.cast_zero]
        have h0 : 0 ≤ 2 * (a + κ) * w366207 := mul_nonneg (by positivity) (by linarith only [w327190])
        exact mul_nonneg (mul_nonneg w294337 (by linarith only [h0, hS0])) (by positivity)
      have hz := hT z0 w333658
      have hlb := w325956 hκ w372949 hc1 w436837 w857782 z0 hz.1.1 hz.1.2 hz.2.1
      rw [← w053812] at hlb
      have w598238 : Y ^ (19 / 20 : ℝ) ≤ w564480 / e1 * N := by
        have h1 : Y ^ (19 / 20 : ℝ) = B ^ (19 / 30 : ℝ) := by
          rw [w850221, ← Real.rpow_mul hB0]; norm_num
        have h2 : B ^ (19 / 30 : ℝ) ≤ (z0.2 : ℝ) ^ (19 / 30 : ℝ) :=
          Real.rpow_le_rpow hB0 hz.2.2.2.1 (by norm_num)
        have h3 := mul_le_mul_of_nonneg_left hz.2.2.1 w412755
        rw [h1, div_mul_eq_mul_div, le_div_iff₀ he1]
        linarith only [mul_le_mul_of_nonneg_left h2 he1.le, hlb, h3]
      have w965106 : Y ^ (5 / 6 : ℝ) ≤ (w564480 / e1) ^ (10 / 11 : ℝ) * N ^ (10 / 11 : ℝ) := by
        calc Y ^ (5 / 6 : ℝ) ≤ Y ^ (19 / 22 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le w722820 (by norm_num)
          _ = (Y ^ (19 / 20 : ℝ)) ^ (10 / 11 : ℝ) := by rw [← Real.rpow_mul w597482.le]; norm_num
          _ ≤ (w564480 / e1 * N) ^ (10 / 11 : ℝ) := Real.rpow_le_rpow (by positivity) w598238 (by norm_num)
          _ = _ := Real.mul_rpow (by positivity) w595136
      have w516372 : w279962 ≤ Y := by
        have : w279962 ≤ w366207 := by rw [w239591]; exact le_trans (le_max_left _ _) (le_max_left _ _)
        linarith
      have w309834 : w261321 ^ 8 ≤ Y := by
        have : w261321 ^ 8 ≤ w366207 := by rw [w239591]; exact le_max_right _ _
        linarith
      have hWp : 0 < w364621 * Y ^ (1 / 6 : ℝ) := by positivity
      have w046396 : ∀ z ∈ T, w784294 * Y ≤ z.1 ∧ w784294 * z.1 ≤ Y ∧ w784294 * Y ^ (3 / 2 : ℝ) ≤ z.2 ∧
          w784294 * z.2 ≤ Y ^ (3 / 2 : ℝ) := by
        intro z hz
        obtain ⟨hu1, hu2⟩ := w167635 z hz
        have hv1 := (hT z hz).2.2.2.1
        have w291978 := (hT z hz).2.2.2.2
        rw [← w166854]
        have hu0 : 0 ≤ (z.1 : ℝ) := le_trans (by positivity) hu1
        have w961853 : 0 ≤ (z.2 : ℝ) := by linarith only [hv1, hB0]
        refine ⟨?_, ?_, ?_, ?_⟩
        · linarith only [mul_le_mul_of_nonneg_right w900134 w597482.le, hu1]
        · have h1 := mul_le_mul_of_nonneg_right w021656 hu0
          have h2 : 1 / (2 * (a + κ)) * (z.1 : ℝ) ≤ Y := by
            rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith only [hu2]
          linarith only [h1, h2]
        · linarith only [mul_le_mul_of_nonneg_right w586522 hB0, hB0, hv1]
        · linarith only [mul_le_mul_of_nonneg_right w586522 w961853, w291978]
      have w819670 := w783207 T
        (fun z => w784294 * Y ≤ z.1 ∧ w784294 * z.1 ≤ Y ∧
          w784294 * Y ^ (3 / 2 : ℝ) ≤ z.2 ∧ w784294 * z.2 ≤ Y ^ (3 / 2 : ℝ))
        (fun z => Y ^ (9 / 4 : ℝ) < |(val G z : ℝ)|) (2 * (a + κ) * Y)
        (w364621 * Y ^ (1 / 6 : ℝ)) hWp w646646
        (fun z hz => ⟨le_trans (by positivity) (w167635 z hz).1, (w167635 z hz).2⟩)
        (fun z hz => ⟨w046396 z hz, not_lt.2 (w823401 hcs w819175 hκ w372949 w722820 hfv w436837 z (hT z hz).1.1
          (hT z hz).2.1 (hT z hz).2.2.1 (by rw [← w166854]; exact (hT z hz).2.2.2.1)
          (by rw [← w166854]; exact (hT z hz).2.2.2.2) hA.le (by rw [← hKG]; exact w309834))⟩)
        (hW Y w516372)
      have w775733 : Y ^ (5 / 6 : ℝ) * Y ^ (1 / 6 : ℝ) = Y := by rw [← Real.rpow_add w597482]; norm_num
      have w157548 : 2 * (a + κ) * Y / (w364621 * Y ^ (1 / 6 : ℝ)) =
          2 * (a + κ) / w364621 * Y ^ (5 / 6 : ℝ) := by
        rw [div_eq_iff hWp.ne']
        calc 2 * (a + κ) * Y = 2 * (a + κ) * (Y ^ (5 / 6 : ℝ) * Y ^ (1 / 6 : ℝ)) := by rw [w775733]
          _ = _ := by field_simp
      have w022138 : 1 ≤ Y ^ (5 / 6 : ℝ) := Real.one_le_rpow w722820 (by norm_num)
      rw [w157548] at w819670
      have w810971 : ((T.image Prod.fst).card : ℝ) ≤ 2 * (2 * (a + κ) / w364621 + 1) * Y ^ (5 / 6 : ℝ) := by
        linarith only [w819670, w022138]
      calc (T.card : ℝ) ≤ ((T.image Prod.fst).card : ℝ) * w871030 := w475648
        _ ≤ (2 * (2 * (a + κ) / w364621 + 1) * Y ^ (5 / 6 : ℝ)) * w871030 := by gcongr
        _ ≤ (2 * (2 * (a + κ) / w364621 + 1) *
            ((w564480 / e1) ^ (10 / 11 : ℝ) * N ^ (10 / 11 : ℝ))) * w871030 := by
            gcongr
        _ = w871030 * (2 * (2 * (a + κ) / w364621 + 1) * (w564480 / e1) ^ (10 / 11 : ℝ)) *
            N ^ (10 / 11 : ℝ) := by ring
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            linarith only [mul_nonneg w294337 (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (a + κ))
              (by linarith only [w327190] : (0 : ℝ) ≤ w366207))]
    · rw [not_le] at w619423
      have h1 : 2 * (a + κ) * w366207 * w871030 ≤
          w871030 * (2 * (a + κ) * w366207 + 2 * (2 * (a + κ) / w364621 + 1) * (w564480 / e1) ^ (10 / 11 : ℝ)) := by
        linarith only [mul_nonneg w294337 hS0]
      calc (T.card : ℝ) ≤ ((T.image Prod.fst).card : ℝ) * w871030 := w475648
        _ ≤ 2 * (a + κ) * Y * w871030 := by gcongr
        _ ≤ 2 * (a + κ) * w366207 * w871030 := by gcongr
        _ ≤ _ := h1.trans (le_mul_of_one_le_right (by positivity) w291740)

end w439130.v648205.w626428.w106244
