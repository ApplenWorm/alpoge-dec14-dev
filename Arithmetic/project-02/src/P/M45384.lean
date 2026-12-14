import P.M89658
import P.M40766

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466

namespace w666924

theorem w527774 {Q : ℝ} {j : ℕ} (hQ : 0 ≤ Q) (h : Q ^ 42 ≤ 2 ^ j) :
    Q ^ 21 ≤ √2 ^ j := by
  have e : (√2 ^ j) ^ 2 = 2 ^ j := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h' : (Q ^ 21) ^ 2 ≤ (√2 ^ j) ^ 2 := by
    rw [e, ← pow_mul]
    exact h
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h'

end w666924

open w666924 in
theorem w278629 : w192270 := by
  intro w566272 w797374 w223887 w680446 w187365 w706993 A n ι _ _ K dep τ
    hN hS R q m hG
  unfold w761396
  intro y e w160648 he w353155
  have hML : w328699 K := w223887 K hN
  obtain ⟨w656390, -, -⟩ := w680446 K dep τ hN hS R q m hG
  obtain ⟨g, hoff, hdist⟩ := w656390
  have w350212 : K.S.w621984 R.I₀ R.I (g • y) (2 * (w225675 y.w219048 + e)) e ((K.Q : ℝ) ^ 10 * K.μ + 1) :=
    w566272 K.S R.F R.I₀ R.I g y e (10 * K.π) _ 1 w353155
      (w187365 K dep τ hN hS R q m g hoff)
  obtain ⟨w110546, w469865, w999239⟩ := hN.depth
  have w850461 : (K.Q : ℝ) ^ 42 ≤ 2 ^ K.j₀ := by exact_mod_cast w110546
  have w973044 : (2 : ℝ) ^ K.j₀ ≤ 2 * (K.Q : ℝ) ^ 42 := by exact_mod_cast w469865
  have w330663 : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast w999239
  have hs : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := w527774 hN.w955518.le w850461
  have hs0 : 0 < √2 ^ K.j₀ := (hN.w654653 21).trans_le hs
  have w975856 := hML.mv g y w160648.1
  have w409663 : K.w698470 (g • y) := w975856.2.2.2.2 w160648
  have hY : 0 ≤ w225675 y.w219048 := w603083 _
  have hδ : 0 ≤ 2 * (w225675 y.w219048 + e) := by positivity
  have w907243 : 2 ^ K.j₀ * (K.Q ^ 10 * K.ρ) ≤ K.S.w392597 := by
    have h2 : 2 * K.Q ^ 42 ≤ K.Q ^ 43 :=
      calc 2 * K.Q ^ 42 ≤ K.Q * K.Q ^ 42 := Nat.mul_le_mul_right _ (by have := hN.w118401; omega)
        _ = K.Q ^ 43 := by ring
    calc 2 ^ K.j₀ * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 43 * (K.Q ^ 10 * K.ρ) :=
          Nat.mul_le_mul_right _ (w469865.trans h2)
      _ = K.Q ^ 53 * K.ρ := by ring
      _ ≤ K.Q ^ 200 * K.ρ :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := hN.w118401; omega) (by norm_num))
      _ ≤ K.S.w392597 := hN.low.1
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.w886673
  have hX : K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left hN.w578368.le (one_le_mul_of_one_le_of_one_le (hN.v523752 10) hρ)
  have w575453 : K.S.w894435 ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    ((hN.w894435.trans (div_le_self hN.w705503.le (hN.v523752 60))).trans hN.low.2.2.1).trans hX
  have w045662 : 0 ≤ K.S.w894435 := by
    have := K.S.w727006.nonneg
    unfold v501792.w894435
    positivity
  have w866059 : (2 : ℝ) ^ K.j₀ * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + K.S.w894435) ≤ K.S.w806956 := by
    have w966046 : 0 ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := hN.w578368.le.trans hX
    have h4 : 4 * (K.Q : ℝ) ^ 42 ≤ (K.Q : ℝ) ^ 190 :=
      le_trans (by linarith [hN.w654653 42]) (hN.w189020 (i := 42) (j := 190) (by norm_num))
    calc (2 : ℝ) ^ K.j₀ * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + K.S.w894435)
        ≤ (2 * (K.Q : ℝ) ^ 42) * (2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀)) :=
          mul_le_mul w973044 (by linarith) (by linarith) (by positivity)
      _ = (4 * (K.Q : ℝ) ^ 42) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 190 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := mul_le_mul_of_nonneg_right h4 w966046
      _ = (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ := by ring
      _ ≤ K.S.w806956 := hN.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + ((K.j₀ : ℝ) + 1) * K.S.w456622 < K.S.card := by
    apply hN.w259079
    have e1 : (K.Q : ℝ) ^ 10 + 1 + ((K.Q : ℝ) ^ 2 + 1) ≤ (K.Q : ℝ) ^ 60 := by
      have a1 := hN.w189020 (i := 2) (j := 10) (by norm_num)
      have a2 := hN.w189020 (i := 10) (j := 60) (by norm_num)
      have a3 := hN.v523752 2
      linarith
    have e2 : ((K.j₀ : ℝ) + 1) * K.S.w456622 ≤ ((K.Q : ℝ) ^ 2 + 1) * K.μ :=
      mul_le_mul (by linarith) hN.w209095 hN.w456622.1 (by positivity)
    have w694113 := mul_le_mul_of_nonneg_right e1 hN.w837146
    linarith [hN.w284973]
  have ha0 : 0 ≤ K.w485201 11 * K.J := mul_nonneg (hN.w317451 11).le hN.w705503.le
  have w350689 : 0 ≤ (K.Q : ℝ) ^ 10 * K.lam * K.J :=
    mul_nonneg (mul_nonneg (hN.w654653 10).le hN.w885716.le) hN.w705503.le
  have ha' : 0 ≤ K.w485201 60 * K.J := mul_nonneg (hN.w317451 60).le hN.w705503.le
  have hμ : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.w705503.le (hN.w654653 60).le
  have main := w797374 K.S R.I₀ R.I _ _ _ _ _ _ R.side.1 (fun l => R.side.2.2 l)
    (w706993 K dep τ hN hS R q m hG) ha0 w350689 ha' hμ
    K.j₀ (g • y) (K.Q ^ 10 * K.ρ) ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) (2 * (w225675 y.w219048 + e)) e _
    w409663 w907243 w866059 w350212 hδ he hcard
  simp only [w975856.2.1] at main
  have hvol : (A.v132842 q).w907786 (R.v749107 q m) = 0 :=
    ((A.v132842 q).w453492 ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.y₀)).2.1
  have w707154 : (A.v132842 q).w907786 (g • R.v749107 q m) = 0 := (A.w713460 q g _).1.trans hvol
  have w857782 : A.w781854 q (g • R.v749107 q m) (g • y) = A.w781854 q (R.v749107 q m) y :=
    (K.S.w727006.twist.inv q g (R.v749107 q m)).2 y w160648.1
  have w944431 := (K.S.w727006.twist.w994276 q (g • R.v749107 q m) (R.v749107 q m) w707154 hvol).2.1 (g • y)
  rw [w975856.2.1, w857782] at w944431
  have w463900 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have w874352 : (m : ℝ) * Real.log (q : ℕ) ≤ K.L := hG.hi.trans (by linarith [hN.w846178.1])
  have w649543 : K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * K.w485201 11 * K.J := by
    have h1 := v479324.w306008.w905924 (K := K) 0
    have h2 := hN.w576254 (a := 2) (i := 11) (j := 13) rfl
    rw [v479324.w306008.w962076] at h1
    calc K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
      _ = 2 * ((K.Q : ℝ) ^ 2 * K.w485201 13) * K.J := by rw [h1]; ring
      _ = 2 * K.w485201 11 * K.J := by rw [h2]
  have w399197 : Real.log (q : ℕ) * (w225675 y.w219048 * dist (g • R.v749107 q m) (R.v749107 q m)) ≤
      2 * K.w485201 11 * K.J * w225675 y.w219048 :=
    calc Real.log (q : ℕ) * (w225675 y.w219048 * dist (g • R.v749107 q m) (R.v749107 q m))
        ≤ Real.log (q : ℕ) * (w225675 y.w219048 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hY) w463900
      _ = ((m : ℝ) * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.lam) * w225675 y.w219048 := by ring
      _ ≤ K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) * w225675 y.w219048 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w874352
            (mul_nonneg (by positivity) hN.w885716.le)) hY
      _ = 2 * K.w485201 11 * K.J * w225675 y.w219048 := by rw [w649543]
  have s1 : -A.w781854 q (R.v749107 q m) y ≤
      -A.w781854 q (R.v749107 q m) (g • y) + 2 * K.w485201 11 * K.J * w225675 y.w219048 := by
    have := (abs_le.1 w944431).1
    linarith
  set P := (K.Q : ℝ) ^ 10 * K.lam * K.J with hP
  set s := √2 ^ K.j₀ with w333378
  have hJY : 0 ≤ K.J * w225675 y.w219048 := mul_nonneg hN.w705503.le hY
  have c0 : P / s ≤ K.w485201 11 * K.J :=
    calc P / s ≤ P / (K.Q : ℝ) ^ 21 := div_le_div_of_nonneg_left w350689 (hN.w654653 21) hs
      _ = K.w485201 11 * K.J := by
          rw [hP, v479324.w306008.w759747]
          field_simp
  have c1 : (K.j₀ : ℝ) * (K.w485201 60 * K.J) * w225675 y.w219048 ≤ K.w485201 11 * K.J * w225675 y.w219048 := by
    have g1 : (K.j₀ : ℝ) * K.w485201 60 ≤ K.w485201 11 :=
      calc (K.j₀ : ℝ) * K.w485201 60 ≤ (K.Q : ℝ) ^ 2 * K.w485201 60 :=
            mul_le_mul_of_nonneg_right w330663 (hN.w317451 60).le
        _ = K.w485201 58 := hN.w576254 rfl
        _ ≤ K.w485201 11 := hN.w841343 (by norm_num)
    calc (K.j₀ : ℝ) * (K.w485201 60 * K.J) * w225675 y.w219048 = ((K.j₀ : ℝ) * K.w485201 60) * (K.J * w225675 y.w219048) := by
          ring
      _ ≤ K.w485201 11 * (K.J * w225675 y.w219048) := mul_le_mul_of_nonneg_right g1 hJY
      _ = K.w485201 11 * K.J * w225675 y.w219048 := by ring
  have c2 : P * (2 * (2 * (w225675 y.w219048 + e)) / s + 2 * (e + K.S.v159054)) =
      4 * (P / s) * w225675 y.w219048 + (4 * (P / s) + 2 * P) * e + 2 * (P * K.S.v159054) := by ring
  have w915672 : 4 * (P / s) * w225675 y.w219048 ≤ 4 * (K.w485201 11 * K.J) * w225675 y.w219048 :=
    mul_le_mul_of_nonneg_right (by linarith) hY
  have w978467 : K.w485201 11 * K.J ≤ P := by
    rw [hP, v479324.w306008.w759747, div_mul_eq_mul_div]
    exact (div_le_self (mul_nonneg hN.w885716.le hN.w705503.le) (hN.v523752 11)).trans
      (by nlinarith [hN.v523752 10, mul_pos hN.w885716 hN.w705503])
  have w905775 : (4 * (P / s) + 2 * P) * e ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J * e := by
    apply mul_le_mul_of_nonneg_right _ he
    have w747348 := hN.w189020 (i := 10) (j := 11) (by norm_num)
    have w583709 : 100 * P ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J := by
      rw [hP]
      have := mul_le_mul_of_nonneg_right w747348 (mul_nonneg hN.w885716.le hN.w705503.le)
      linarith
    linarith
  have w383179 : P * K.S.v159054 ≤ K.w485201 50 * K.J :=
    calc P * K.S.v159054 ≤ P * (1 / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_left hN.tr.1 w350689
      _ = K.w485201 50 * K.J := by
          rw [hP, v479324.w306008.w759747]
          field_simp
  have w550517 : 8 * (K.w485201 11 * K.J) * w225675 y.w219048 ≤ K.w485201 10 * K.J * w225675 y.w219048 := by
    apply mul_le_mul_of_nonneg_right _ hY
    have := mul_le_mul_of_nonneg_right (hN.w059576 (i := 10) (j := 11) (by norm_num)) hN.w705503.le
    linarith [ha0]
  have w548892 : 2 * (K.w485201 50 * K.J) + K.J / (K.Q : ℝ) ^ 60 ≤ K.w485201 40 * K.J := by
    have f1 : K.J / (K.Q : ℝ) ^ 60 ≤ K.w485201 60 * K.J := by
      rw [v479324.w306008.w759747, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hN.w705503.le hN.w582702)
        (hN.w654653 60).le
    have f2 : K.w485201 50 * K.J ≤ K.w485201 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.w841343 (by norm_num)) hN.w705503.le
    have w207706 : K.w485201 60 * K.J ≤ K.w485201 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.w841343 (by norm_num)) hN.w705503.le
    have w816711 : 100 * (K.w485201 41 * K.J) ≤ K.w485201 40 * K.J := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hN.w059576 (by norm_num)) hN.w705503.le
    have w337210 : 0 ≤ K.w485201 41 * K.J := mul_nonneg (hN.w317451 41).le hN.w705503.le
    linarith
  rw [c2] at main
  linarith [main, s1, c1, w915672, w905775, w383179, w550517, w548892]

end w439130.w906888.w682013.v992012
