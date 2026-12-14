import P.M70210

section

noncomputable section
namespace w439130.w000119
open w439130.v896959

private theorem w801198 {T q s u r l K' h o A N : ℝ} (hT : 8 ≤ T) (hq : 3 ≤ q) (hs : 0 ≤ s)
    (hu : 1 ≤ u)
    (hr : r = 6 * q * u) (hl : l = 6 * u * (q + 1) * (s + 1)) (hK : 4 * q ≤ K') (hh : 0 < h)
    (ho : 0 ≤ o)
    (w638113 : 3 * (K' * (T * (l - (2 * s + 1)))) * o ≤ h) (hA : A ≤ q * h + o)
    (hN : N ≤ (q - 2 - 1 / u) * h) :
    (K' * (T * (l - (2 * s + 1))) + 2 * T * (l + s)) * (h + o)
        - T * ((r - 1) * l - (s + 1) * r) / r * (q * h - A + o) + h ≤
      T * (l - (2 * s + 1)) * (K' * (h - o) + (1 - 2 / r) * A - N - o) := by
  have hu0 : 0 < u := by linarith
  replace hK : 12 ≤ K' := by linarith
  have hr0 : 0 < r := by rw [hr]; positivity
  have w367731 : 2 ≤ r := by rw [hr]; nlinarith
  have h4 : 4 ≤ u * (q + 1) := by nlinarith
  have w856282 : 24 * (s + 1) ≤ l := by
    rw [hl]; nlinarith [mul_le_mul_of_nonneg_right h4 (by linarith : (0:ℝ) ≤ s + 1)]
  have w404670 : 0 ≤ T := by linarith
  set G := T * (l - (2 * s + 1)) with hG
  have w736210 : 0 ≤ G := mul_nonneg w404670 (by linarith)
  set c := T * s + T * (l - 4 * s - 2) / r with hc
  have hc0 : 0 ≤ c := add_nonneg (mul_nonneg w404670 hs)
      (div_nonneg (mul_nonneg w404670 (by linarith)) hr0.le)
  have hA' : c * A ≤ c * (q * h + o) := mul_le_mul_of_nonneg_left hA hc0
  have hN' : G * N ≤ G * ((q - 2 - 1 / u) * h) := mul_le_mul_of_nonneg_left hN w736210
  have h3 : G * (1 - 2 / r) * (q * h + o) - G * ((q - 2 - 1 / u) * h) - G * o =
      G * (2 + 2 / (3 * u)) * h - 2 * G * o / r := by
    rw [hr]; field_simp; ring
  have h5 : G * (2 / (3 * u)) = T * (4 * (q + 1) * (s + 1)) - T * (2 * (2 * s + 1)) / (3 * u) := by
    rw [hG, hl]; field_simp; ring
  have w911673 : T * (2 * (2 * s + 1)) / (3 * u) ≤ T * (2 * (2 * s + 1)) / 3 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have h7 : 13 * T ≤ G * (2 + 2 / (3 * u)) - 2 * T * (l + s) := by
    have e : G * (2 + 2 / (3 * u)) = 2 * G + G * (2 / (3 * u)) := by ring
    rw [e, h5, hG]
    nlinarith [mul_nonneg (mul_nonneg w404670 (by linarith : (0:ℝ) ≤ q - 3))
        (by linarith : (0:ℝ) ≤ s + 1),
      mul_nonneg w404670 hs]
  have w376869 : 13 * T * h ≤ (G * (2 + 2 / (3 * u)) - 2 * T * (l + s)) * h :=
    mul_le_mul_of_nonneg_right h7 hh.le
  have w004267 : 2 * G * o / r ≤ G * o := by
    rw [div_le_iff₀ hr0]; nlinarith [mul_nonneg w736210 ho]
  have w754179 : 2 * T * (l + s) * o ≤ 3 * G * o := by
    apply mul_le_mul_of_nonneg_right _ ho; rw [hG]; nlinarith
  have w206190 : 12 * G * o ≤ K' * G * o := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK w736210) ho
  have e : G * (K' * (h - o) + (1 - 2 / r) * A - N - o) -
      ((K' * G + 2 * T * (l + s)) * (h + o)
        - (T * (l - (s + 1)) - T * l / r) * (q * h - A + o) + h) =
      (c * (q * h + o) - c * A) + (G * ((q - 2 - 1 / u) * h) - G * N) +
      (G * (1 - 2 / r) * (q * h + o) - G * ((q - 2 - 1 / u) * h) - G * o) - 2 * K' * G * o
        - 2 * T * (l + s) * (h + o) - h := by
    rw [hc, hG]; ring
  have hgr : T * ((r - 1) * l - (s + 1) * r) / r = T * (l - (s + 1)) - T * l / r := by
    field_simp; ring
  rw [hgr]
  rw [h3] at e
  have w112154 : 8 * h ≤ T * h := mul_le_mul_of_nonneg_right hT hh.le
  linarith

private theorem w841082 {K D g q h o A : ℝ} (hg : 0 ≤ g)
    (w333139 : g * (q * h + o) ≤ K * (h + o))
    (hD : 0 ≤ D) (w094721 : 0 ≤ h + o) (w671926 : 0 ≤ A) :
    0 ≤ (K + D) * (h + o) - g * (q * h - A + o) := by
  have h1 : g * (q * h - A + o) ≤ g * (q * h + o) := mul_le_mul_of_nonneg_left (by linarith) hg
  nlinarith [mul_nonneg hD w094721]

private theorem w484654 {q r : ℕ} {h o A J : ℝ} (w : w667447 r → ℝ) (hq : 2 ≤ q)
    (hr : 0 < r)
    (w513829 : 0 < J) (ho : 0 ≤ o) : w191924 q r (w726179 q r h o A J w) = (h + o) / J := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have e1 : w726179 q r h o A J w w667447.w136368 = (h + o) / J := by simp [w726179]
  have e2 : w726179 q r h o A J w w667447.v198511 = (h + o) / J := by simp [w726179]
  have w694113 : w726179 q r h o A J w w667447.beta = (q * h - A + o) / (r * J) := by simp [w726179]
  have w033666 : w726179 q r h o A J w w667447.v537254 = (A + o) / J := by simp [w726179]
  have hb : ((r : ℝ) * ((q * h - A + o) / (r * J)) + (A + o) / J) / q ≤ (h + o) / J := by
    rw [show (r : ℝ) * ((q * h - A + o) / (r * J)) + (A + o) / J = (q * h + 2 * o) / J by
      field_simp; ring]
    rw [div_div, div_le_div_iff₀ (by positivity) w513829]
    nlinarith [mul_nonneg ho w513829.le]
  rw [w191924, e1, e2, w694113, w033666, max_eq_left hb, max_self]

theorem w708861 : w699090 := by
  intro d q t s m κ h o A N w hd hq hh ho w638113 w671926 hA hN
  have hr0 : 0 < w265872 q t := by unfold w265872; positivity
  have w367731 : 2 ≤ w265872 q t := by unfold w265872; nlinarith
  have w599581 : 6 * (s + 1) ≤ w246861 s q t := by
    have : 6 * 1 * 1 * (s + 1) ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr <;> omega
    unfold w246861; omega
  have w721173 : 2 * s + 1 ≤ w246861 s q t := by omega
  have w573582 : (s + 1) * w265872 q t ≤ (w265872 q t - 1) * w246861 s q t := by
    calc (s + 1) * w265872 q t ≤ w246861 s q t := by
          unfold w265872 w246861
          calc (s + 1) * (6 * q * (t + 1)) = 6 * (t + 1) * q * (s + 1) := by ring
            _ ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr; omega
      _ ≤ (w265872 q t - 1) * w246861 s q t := Nat.le_mul_of_pos_left _ (by omega)
  have hP : 4 * q ≤ w182598 q m := by unfold w182598; nlinarith
  have hk : 10 * (2 * w182598 q m + 9 * d * q) ≤ w160667 s m κ d q t := by
    have w877104 : 1 ≤ d * q := by nlinarith
    have h1 : 100 * d * q * w182598 q m ≤ w160667 s m κ d q t := by
      unfold w160667 w336478
      calc 100 * d * q * w182598 q m = 100 * d * q * 1 * (w182598 q m + 0 + 0 + 0) := by ring
        _ ≤ _ := by gcongr <;> first | exact Nat.one_le_pow _ _ hr0 | exact Nat.zero_le _
    nlinarith [Nat.mul_le_mul w877104 (show 12 ≤ w182598 q m by omega)]
  set l := w246861 s q t with hl
  set T : ℝ := (w355979 m : ℝ) with hT
  set K' : ℝ := (w182598 q m : ℝ) with hK'
  have w795835 : 8 ≤ T := by rw [hT, w355979]; push_cast; nlinarith
                               [sq_nonneg (m : ℝ), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hrR : (w265872 q t : ℝ) = 6 * q * ((t : ℝ) + 1) := by rw [w265872]; push_cast; ring
  have w633280 : (l : ℝ) = 6 * ((t : ℝ) + 1) * (q + 1) * (s + 1) := by
    rw [hl, w246861]; push_cast; ring
  have hG : (w798814 s l m : ℝ) = T * (l - (2 * s + 1)) := by
    rw [w798814, Nat.cast_mul, Nat.cast_sub w721173]; push_cast; ring
  have hg : (w507319 (w265872 q t) s l m : ℝ) =
      T * ((w265872 q t - 1) * l - (s + 1) * w265872 q t) := by
    rw [w507319, Nat.cast_mul, Nat.cast_sub w573582, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ w265872 q t)]
    push_cast; ring
  have hK : (w701306 q s l m : ℝ) = K' * (T * (l - (2 * s + 1))) := by rw [w701306, Nat.cast_mul, hG]
  have hD : (v258190 s l m : ℝ) = 2 * T * (l + s) := by rw [v258190]; push_cast; ring
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hr' : (0 : ℝ) < w265872 q t := by exact_mod_cast hr0
  have w513829 : 0 < w618599 d q m h := by unfold w618599; positivity
  have hW := w484654 (h := h) (A := A) w (by omega : 2 ≤ q) hr0 w513829 ho
  have hS : w911179 d q (w265872 q t) s l m κ
      (w726179 q (w265872 q t) h o A (w618599 d q m h) w) 0 =
      d / w618599 d q m h * ((w701306 q s l m + v258190 s l m) * (h + o)
        - w507319 (w265872 q t) s l m / (w265872 q t : ℝ) * (q * h - A + o)) := by
    rw [w911179, hW]; simp only [w726179]; simp
    field_simp
  have w040100 : (l : ℝ) ≤ 4 * (l - (2 * s + 1)) := by
    have : ((6 * (s + 1) : ℕ) : ℝ) ≤ l := by exact_mod_cast w599581
    push_cast at this; linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have w404670 : (0 : ℝ) ≤ T := by linarith
  have w736210 : 0 ≤ T * ((l : ℝ) - (2 * s + 1)) := mul_nonneg w404670 (by linarith)
  have hP' : 4 * (q : ℝ) ≤ K' := by rw [hK']; exact_mod_cast hP
  have hgl : (w507319 (w265872 q t) s l m : ℝ) / w265872 q t ≤ T * l := by
    rw [div_le_iff₀ hr']
    have : w507319 (w265872 q t) s l m ≤ w355979 m * (l * w265872 q t) := by
      unfold w507319
      exact Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans
          (by rw [Nat.mul_comm l]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
    have : (w507319 (w265872 q t) s l m : ℝ) ≤ w355979 m * (l * w265872 q t) := by exact_mod_cast this
    rw [hT]; linarith
  have w545346 : 0 ≤ (q : ℝ) * h + o := by positivity
  have hX : 0 ≤ ((w701306 q s l m : ℝ) + v258190 s l m) * (h + o)
      - w507319 (w265872 q t) s l m / (w265872 q t : ℝ) * (q * h - A + o) := by
    apply w841082 (by positivity) _ (by positivity) (by positivity) w671926
    rw [hK]
    have e1 := mul_le_mul_of_nonneg_right hgl w545346
    have e2 := mul_le_mul_of_nonneg_right w040100 w404670
    have w694113 := mul_le_mul_of_nonneg_right hP' (mul_nonneg w736210 hh.le)
    have w033666 := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ K' by linarith) (mul_nonneg w736210 ho)
    have w574061 := mul_le_mul_of_nonneg_right e2 w545346
    linarith only [e1, w694113, w033666, w574061]
  refine ⟨by rw [hS]; exact mul_nonneg (by positivity) hX, ?_⟩
  have w942730 : (10 * (2 * K' + 9 * d * q) : ℝ) ≤ w160667 s m κ d q t := by
    rw [hK']; exact_mod_cast hk
  have w510383 : 1 / (w160667 s m κ d q t : ℝ) ≤ d / w618599 d q m h * h := by
    rw [show (d : ℝ) / w618599 d q m h * h = 1 / (10 * (2 * K' + 9 * d * q)) by
      unfold w618599; rw [hK']; field_simp]
    exact one_div_le_one_div_of_le (by positivity) w942730
  have w319486 : 3 * (K' * (T * (l - (2 * s + 1)))) * o ≤ h := by
    rw [hK] at w638113; linarith only [w638113, mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) ho]
  have key := w801198 (u := (t : ℝ) + 1) w795835 hq' hs0
      (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
    hrR w633280 hP' hh ho w319486 hA hN
  have w213934 : 0 ≤ (d : ℝ) / w618599 d q m h := by positivity
  have w415429 := mul_le_mul_of_nonneg_left key w213934
  rw [hS, hK, hD, hG, hg]
  calc _ ≤ (d : ℝ) / w618599 d q m h * ((K' * (T * (l - (2 * s + 1))) + 2 * T * (l + s)) * (h + o) -
          T * ((w265872 q t - 1) * l - (s + 1) * w265872 q t) / w265872 q t * (q * h - A + o)) +
          d / w618599 d q m h * h := by gcongr
    _ = (d : ℝ) / w618599 d q m h * ((K' * (T * (l - (2 * s + 1))) + 2 * T * (l + s)) * (h + o) -
          T * ((w265872 q t - 1) * l - (s + 1) * w265872 q t) / w265872 q t *
              (q * h - A + o) + h) := by ring
    _ ≤ _ := w415429
    _ = _ := by ring

end w439130.w000119
