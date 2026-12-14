import P.M89658
import P.M40766
import P.M77512

section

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
  have w350212 : K.S.v735472 R.I (g • y) (2 * (w225675 y.w219048 + e)) e ((K.Q : ℝ) ^ 10 * K.μ + 1) :=
    (w566272 K.S R.F).sym R.I g y e (10 * K.π) _ 1 w353155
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
  have main := w797374 K.S R.I _ _ _ _ _ _ (w706993 K dep τ hN hS R q m hG) ha0 w350689 ha' hμ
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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289)
open w439130.G (w036615 w536022)

section
variable {A : v166225} {n : ℕ} {K : v479324 A n}

private theorem w115755 (h : K.w306008) {ℓ N X₀ w974918 : ℝ} (hN : 1 ≤ N) (hℓ : 0 ≤ ℓ)
    (w453151 : ℓ ≤ K.L) (w640087 : 0 ≤ X₀) (w279851 : K.L * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2)
    (w593295 : 0 ≤ w974918) (w813441 : w974918 ≤ N * (K.Q * K.lam)) :
    ℓ * (N * K.w485201 50 * X₀ + K.w485201 60 * (w974918 + 2 * (N * K.w485201 50)) + 1) ≤
      N * ((K.w485201 9 - 2 * K.w485201 10) * K.lam * K.J) := by
  have w513829 := h.w705503
  have w605702 := h.w885716
  have hQ := h.w955518
  have hL := h.w848826
  have w595136 : 0 ≤ N := zero_le_one.trans hN
  have hP : 0 ≤ N * (K.lam * K.J) := mul_nonneg w595136 (mul_nonneg w605702.le w513829.le)
  have w406841 : (K.Q : ℝ) ^ 8 * K.w485201 50 = K.w485201 42 :=
    h.w576254 (a := 8) (i := 42) (j := 50) (by norm_num)
  have w776187 : (K.Q : ℝ) ^ 31 * K.w485201 73 = K.w485201 42 :=
    h.w576254 (a := 31) (i := 42) (j := 73) (by norm_num)
  have eL : K.L * K.w485201 60 = K.w485201 73 * K.J := v479324.w306008.w905924 60
  have b₁ : ℓ * (N * K.w485201 50 * X₀) ≤ K.w485201 42 * (N * (K.lam * K.J)) / 2 := by
    have hX : ℓ * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 :=
      (mul_le_mul_of_nonneg_right w453151 w640087).trans w279851
    calc ℓ * (N * K.w485201 50 * X₀) = (N * K.w485201 50) * (ℓ * X₀) := by ring
      _ ≤ (N * K.w485201 50) * ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2) :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg w595136 (h.w317451 50).le)
      _ = K.w485201 42 * (N * (K.lam * K.J)) / 2 := by rw [← w406841]; ring
  have b₂ : ℓ * (K.w485201 60 * (w974918 + 2 * (N * K.w485201 50))) ≤ K.w485201 42 * (N * (K.lam * K.J)) := by
    have w502008 : K.w485201 50 ≤ K.lam := (h.w841343 (Nat.zero_le 50)).trans_eq v479324.w306008.w962076
    have w660186 : w974918 + 2 * (N * K.w485201 50) ≤ N * (K.Q * K.lam) + 2 * (N * K.lam) := by
      have := mul_le_mul_of_nonneg_left w502008 w595136
      linarith
    have w376242 : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 31 := by
      have h1 := h.w189020 (i := 1) (j := 31) (by norm_num)
      rw [pow_one] at h1
      linarith [h.w521076]
    have w264636 := (h.w317451 60).le
    have w153027 := (h.w317451 73).le
    calc ℓ * (K.w485201 60 * (w974918 + 2 * (N * K.w485201 50)))
        ≤ K.L * (K.w485201 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) :=
          mul_le_mul w453151 (mul_le_mul_of_nonneg_left w660186 w264636)
            (mul_nonneg w264636 (add_nonneg w593295
              (mul_nonneg zero_le_two (mul_nonneg w595136 (h.w317451 50).le)))) hL.le
      _ = (K.w485201 73 * ((K.Q : ℝ) + 2)) * (N * (K.lam * K.J)) := by
          rw [show K.L * (K.w485201 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) =
            (K.L * K.w485201 60) * ((K.Q : ℝ) + 2) * (N * K.lam) by ring, eL]; ring
      _ ≤ (K.w485201 73 * (K.Q : ℝ) ^ 31) * (N * (K.lam * K.J)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w376242 w153027) hP
      _ = K.w485201 42 * (N * (K.lam * K.J)) := by rw [← w776187]; ring
  have b₃ : ℓ ≤ K.w485201 42 * (N * (K.lam * K.J)) := by
    have w065034 : K.L ≤ K.J := div_le_self w513829.le (h.v523752 13)
    have h1 : 1 ≤ K.w485201 42 * N * K.lam :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (h.w829988 (by norm_num)) hN) h.w582702
    calc ℓ ≤ K.J := w453151.trans w065034
      _ ≤ (K.w485201 42 * N * K.lam) * K.J := le_mul_of_one_le_left w513829.le h1
      _ = K.w485201 42 * (N * (K.lam * K.J)) := by ring
  have hm : 2 * K.w485201 10 + 3 * K.w485201 42 ≤ K.w485201 9 := by
    have c₁ := h.w059576 (i := 9) (j := 10) (by norm_num)
    have c₂ := h.w059576 (i := 41) (j := 42) (by norm_num)
    have c₃ := h.w841343 (i := 9) (j := 41) (by norm_num)
    linarith [h.w317451 9, h.w317451 10, h.w317451 42]
  have w780938 := mul_le_mul_of_nonneg_right hm hP
  have w325837 : 0 ≤ K.w485201 42 * (N * (K.lam * K.J)) := mul_nonneg (h.w317451 42).le hP
  have hsplit : ℓ * (N * K.w485201 50 * X₀ + K.w485201 60 * (w974918 + 2 * (N * K.w485201 50)) + 1) =
      ℓ * (N * K.w485201 50 * X₀) + ℓ * (K.w485201 60 * (w974918 + 2 * (N * K.w485201 50))) + ℓ := by ring
  have hgoal : N * ((K.w485201 9 - 2 * K.w485201 10) * K.lam * K.J) =
      K.w485201 9 * (N * (K.lam * K.J)) - 2 * (K.w485201 10 * (N * (K.lam * K.J))) := by ring
  have w584416 : 2 * (K.w485201 10 * (N * (K.lam * K.J))) + 3 * (K.w485201 42 * (N * (K.lam * K.J))) ≤
      K.w485201 9 * (N * (K.lam * K.J)) := by
    have : (2 * K.w485201 10 + 3 * K.w485201 42) * (N * (K.lam * K.J)) =
        2 * (K.w485201 10 * (N * (K.lam * K.J))) + 3 * (K.w485201 42 * (N * (K.lam * K.J))) := by ring
    linarith
  rw [hsplit, hgoal]
  linarith
end

theorem w943989 : w488538 := by
  intro w850199 w514295 w322754 w745768 w676694 w400779 A n ι _ _ K dep τ h hs R q m hg N s t y
    hN hst hy
  have w785338 := w850199 K dep τ h hs
  have w341874 := w514295 K dep τ h hs
  have hq : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
  have w463900 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg hq
  have w122429 : 0 ≤ (m : ℝ) * Real.log ((q : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) w463900
  have w453151 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hg.hi.trans (by linarith [h.w846178.1])
  obtain ⟨a, w855060, w631855, w048191, w868256⟩ :=
    w322754 K dep τ h hs N s t ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) hst hg.lo
  have w411013 : K.w765278 R.Z (K.w581994 (w529675 K dep)) a y (N * K.w485201 50) 10 (K.Q ^ 10) :=
    w745768 K h (v929462 K dep τ) R.Z a ((N : ℝ≥0) • G.wt dep s t) y _ _ _ R.w024166.1 w785338.w999859 w785338.kind.2
      w855060 w631855 hy
  have w002935 : K.S.w889322 R.Z ((10 : ℕ) * K.π) :=
    ((w676694 K h).2 R.Z (v115716 K dep) R.w024166 w785338.card.1).1 (fun α => (w785338.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + 1 ≤ K.Q ^ 59 := by
    have h1 := h.w695891 (i := 10) (j := 59) (by norm_num)
    have h2 := h.w078410 10
    omega
  have dst := (w400779 K h R.Z (K.w581994 (w529675 K dep)) a (v604374 K dep τ) y R.y₀ (N * K.w485201 50) (K.w485201 60)
    10 100 (K.Q ^ 10) 1 w002935 w411013 R.w595336 le_rfl (by norm_num) hc).2.1
  have w427330 := ((A.v132842 q).w429547 y ((m : ℝ≥0) • R.y₀)).1
  rw [w560912.w500733, w903466.w659468, NNReal.coe_natCast] at w427330
  have hb : Real.log ((q : ℕ) : ℝ) * ((m : ℝ) * w530770 y.w219048 R.y₀.w219048) ≤
      Real.log ((q : ℕ) : ℝ) * (A.v132842 q).b y (R.v749107 q m) :=
    mul_le_mul_of_nonneg_left w427330 w463900
  have w640087 : 0 ≤ w113447 K.S (v604374 K dep τ) 0 := by unfold w113447; exact Real.sqrt_nonneg _
  have w593295 : 0 ≤ w113447 K.S a 0 := by unfold w113447; exact Real.sqrt_nonneg _
  have hI : (m : ℝ) * Real.log ((q : ℕ) : ℝ) * (w915440 K.S (fun x => (a x : ℝ))
      (fun x => (v604374 K dep τ x : ℝ)) - (N * K.w485201 50 * w113447 K.S (v604374 K dep τ) 0 +
        K.w485201 60 * (w113447 K.S a 0 + 2 * (N * K.w485201 50)) + 1)) ≤
      (m : ℝ) * Real.log ((q : ℕ) : ℝ) * w530770 y.w219048 R.y₀.w219048 :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 dst).1]) w122429
  have w032394 := w115755 h (N := N) (Nat.one_le_cast.2 hN) w122429 w453151 w640087 w341874.all w593295 w048191
  linarith [w868256, hI, hb, w032394]

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389)
open w439130.E.w816080 (v987712 v405171)
open w439130.G (w036615 w536022)

private theorem w036494 {σ : Type} [Finite σ] (Z : σ → v936915) (w512847 : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  (w080701.Loc.v361912 w512847).comp f

private theorem w962568 {σ τ : Type} (g : w354531) (φ : (σ → ℤ) → τ → ℤ) (Z : σ → v936915) :
    w060389 g (v987712 φ Z) = v987712 φ (w060389 g Z) :=
  rfl

theorem w272708 : w003868 := by
  intro w803123 w265442 w460165 w086643 A n ι _ _ K dep τ hN hS R q m hG z hz
  obtain ⟨-, -, -, -, w419093, -, -, -, -, w970287, hComp, -, -, -, -, -, -, -, -, -, -, -, -, w607907,
    w851231, -, -, -, -, -⟩ := w439130.E.w730737
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨⟨w778375, w656620, w546845⟩, w285893, -⟩ := w086643 K dep τ hN hS R q m hG
  have w333706 := w803123 K dep τ hN hS
  have w862524 := w265442 K dep τ hN hS
  have w512847 : ∀ α, Loc (R.Z α) := R.w024166.1
  have hπ := hN.w987722.1
  have w143018 : v405171 (fun β : w036615 dep => (Sum.inr (β, false) : w529675 K dep)) (fun β => .inr (β, true)) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have w277716 : ∀ (β : w036615 dep) (I : K.C), |((y (G.w036615.v153197 β) I : ℤ) : ℝ)| *
      Real.exp (v115716 K dep (.inr (β, true)) + 2 * K.x * K.r + K.w922789) ≤
        Real.exp (v115716 K dep (.inr (β, false))) := by
    intro β I
    simp only [v115716]
    calc |((y (G.w036615.v153197 β) I : ℤ) : ℝ)| * Real.exp (K.w922789 + 2 * K.x * K.r + K.w922789)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.w922789 + 2 * K.x * K.r + K.w922789) :=
          mul_le_mul_of_nonneg_right (hy _ _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.w922789 + 2 * K.x * K.r) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp K.w085161 := Real.exp_le_exp.2 (by linarith [hN.w846178.1, hN.w846178.2.2.2.1])
  obtain ⟨w327204, w832956⟩ := ((w460165 K hN).2 R.Z (v115716 K dep) R.w024166 w333706.card.1).2.2
    (fun β : w036615 dep => (Sum.inr (β, false) : w529675 K dep)) (fun β => .inr (β, true))
    (fun β => y (G.w036615.v153197 β)) w143018 w277716
  have hW : w932892 (w060389 w327204 R.Z) (v987712 (w950052 K dep y) R.Z) (K.π / 4) := w832956
  have w026338 : w932892 (w060389 w327204 (R.Z ∘ Prod.map Sum.inl id))
      (fun (x : w001217 K dep × K.C) (ω : w131897) => v987712 (w950052 K dep y) R.Z (.inl x.1, x.2) ω) (K.π / 4) :=
    w419093 _ _ _ hW fun (x : w001217 K dep × K.C) v => v (.inl x.1, x.2)
  have w823749 : (fun (x : w001217 K dep × K.C) (ω : w131897) => v987712 (w950052 K dep y) R.Z (.inl x.1, x.2) ω) =
      R.Z ∘ Prod.map Sum.inl id := by
    funext x ω
    exact w862524.w813223 y _ x.1 x.2
  rw [w823749] at w026338
  have w040182 : dist (w327204 • R.v749107 q m) (R.v749107 q m) ≤ m * (3 * K.w485201 60) :=
    w285893 w327204 (le_trans w026338 (by linarith))
  refine ⟨w778375⁻¹ * w327204 * w778375, ?_, ?_⟩
  ·
    have hdist : dist ((w778375⁻¹ * w327204 * w778375) • R.v749107 q m) (R.v749107 q m) ≤
        2 * dist (w778375 • R.v749107 q m) (R.v749107 q m) + dist (w327204 • R.v749107 q m) (R.v749107 q m) := by
      calc dist ((w778375⁻¹ * w327204 * w778375) • R.v749107 q m) (R.v749107 q m)
          = dist (w327204 • w778375 • R.v749107 q m) (w778375 • R.v749107 q m) := by
            rw [mul_smul, mul_smul, ← _root_.dist_smul w778375, smul_inv_smul]
        _ ≤ dist (w327204 • w778375 • R.v749107 q m) (w327204 • R.v749107 q m) + dist (w327204 • R.v749107 q m) (R.v749107 q m) +
            dist (R.v749107 q m) (w778375 • R.v749107 q m) := dist_triangle4 _ _ _ _
        _ = 2 * dist (w778375 • R.v749107 q m) (R.v749107 q m) + dist (w327204 • R.v749107 q m) (R.v749107 q m) := by
            rw [_root_.dist_smul, dist_comm (R.v749107 q m)]; ring
    have w463900 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have w418460 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hG.hi.trans (by linarith [hN.w846178.1])
    have w513829 := hN.w705503
    have w341140 : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.w485201 11 * K.J := by
      have h1 : K.L * K.w485201 0 = K.w485201 13 * K.J := v479324.w306008.w905924 0
      have h2 : (K.Q : ℝ) ^ 2 * K.w485201 13 = K.w485201 11 := hN.w576254 rfl
      rw [v479324.w306008.w962076] at h1
      calc K.L * ((K.Q : ℝ) ^ 2 * K.lam) = (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
        _ = K.w485201 11 * K.J := by rw [h1, ← mul_assoc, h2]
    have w776187 : K.L * K.w485201 60 = K.w485201 73 * K.J := v479324.w306008.w905924 60
    have w153027 : K.w485201 73 ≤ K.w485201 11 := hN.w841343 (by norm_num)
    have w206190 : 100 * K.w485201 11 ≤ K.w485201 10 := hN.w059576 (by norm_num)
    have w863543 := hN.w317451 11
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.w485201 60 :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hN.w955518.le 2) hN.w885716.le))
        (mul_nonneg (by norm_num) (hN.w317451 60).le)
    calc Real.log ((q : ℕ) : ℝ) * dist ((w778375⁻¹ * w327204 * w778375) • R.v749107 q m) (R.v749107 q m)
        ≤ Real.log ((q : ℕ) : ℝ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam)) + m * (3 * K.w485201 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) w463900
      _ = ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.w485201 60) := by
          ring
      _ ≤ K.L * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.w485201 60) := mul_le_mul_of_nonneg_right w418460 hB
      _ = (4 * K.w485201 11 + 3 * K.w485201 73) * K.J := by
          linear_combination 4 * w341140 + 3 * w776187
      _ ≤ K.w485201 10 * K.J := mul_le_mul_of_nonneg_right (by linarith) w513829.le
  ·
    have w926895 : w932892 (w060389 w778375 R.F) (fun (x : w536022 dep × K.C) (ω : w131897) =>
        w038678 (w318681 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (v929462 K dep τ x.1, x.2))
        (K.π / 4) :=
      w419093 _ _ _ w656620 fun (x : w536022 dep × K.C) v => v (v929462 K dep τ x.1, x.2)
    have w023921 : ∀ x, Loc (w060389 w778375 R.F x) := fun x => (w512847 _).w205776 w778375
    have w983509 : ∀ x : w536022 dep × K.C, Loc (fun ω : w131897 =>
        w038678 (w318681 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (v929462 K dep τ x.1, x.2)) :=
      fun x => w036494 R.Z w512847 fun v =>
        w038678 (w318681 K dep τ (((q : ℕ) : ℤ) ^ m)) v (v929462 K dep τ x.1, x.2)
    have E2 := w970287 _ _ _ w327204 w023921 w983509 w926895
    have w608183 : w932892 (w060389 w327204 (fun (x : w536022 dep × K.C) (ω : w131897) =>
          w038678 (w318681 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (v929462 K dep τ x.1, x.2)))
        (fun (x : w536022 dep × K.C) (ω : w131897) =>
          w038678 (w318681 K dep τ (((q : ℕ) : ℤ) ^ m)) (w950052 K dep y fun α => R.Z α ω)
            (v929462 K dep τ x.1, x.2)) (K.π / 4) :=
      w419093 _ _ _ hW fun (x : w536022 dep × K.C) v =>
        w038678 (w318681 K dep τ (((q : ℕ) : ℤ) ^ m)) v (v929462 K dep τ x.1, x.2)
    have w248003 : (fun (x : w536022 dep × K.C) (ω : w131897) =>
          w038678 (w318681 K dep τ (((q : ℕ) : ℤ) ^ m)) (w950052 K dep y fun α => R.Z α ω)
            (v929462 K dep τ x.1, x.2)) =
        v987712 (w093002 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * v153280 K τ l))
          (fun (x : w536022 dep × K.C) (ω : w131897) =>
            w038678 (w318681 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (v929462 K dep τ x.1, x.2)) := by
      funext x ω
      have h := congrFun (w862524.w598444 (((q : ℕ) : ℤ) ^ m) y fun α => R.Z α ω) x
      simp only [pow_mul]
      exact h
    rw [w248003] at w608183
    have E6 := w419093 _ _ _ (w607907 _ _ _ w926895) fun (x : w536022 dep × K.C) v =>
      w093002 K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * v153280 K τ l)) v x
    have T : w932892 (w060389 w327204 (w060389 w778375 R.F))
        (v987712 (w093002 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * v153280 K τ l)) (w060389 w778375 R.F))
        (K.π / 4 + K.π / 4 + K.π / 4) :=
      w851231 _ _ _ _ _ (w851231 _ _ _ _ _ E2 w608183) E6
    have w262874 : ∀ x, Loc (w060389 w327204 (w060389 w778375 R.F) x) := fun x => ((w512847 _).w205776 w778375).w205776 w327204
    have w805789 : ∀ x, Loc (v987712 (w093002 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * v153280 K τ l))
        (w060389 w778375 R.F) x) := fun x =>
      w036494 (w060389 w778375 R.F) w023921 fun v =>
        w093002 K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * v153280 K τ l)) v x
    have E7 := w970287 _ _ _ w778375⁻¹ w262874 w805789 T
    have hInv : w060389 w778375⁻¹ (w060389 w778375 R.F) = R.F := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : w060389 (w778375⁻¹ * w327204 * w778375) R.F = w060389 w778375⁻¹ (w060389 w327204 (w060389 w778375 R.F)) := by
      rw [hComp, hComp]
    rw [w962568, hInv, ← hH] at E7
    exact le_trans E7 (by linarith)

end w439130.w906888.w682013.v992012

end

end
