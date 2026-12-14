import P.M74246
import P.M66878

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400

theorem w639521 : ∀ x : ℕ, x < 2 ^ x
  | 0 => Nat.one_pos
  | x + 1 => by
    have h := w639521 x
    rw [pow_succ]
    linarith

theorem w943139 (Q : ℕ) : Q ^ 19 ≤ 2 ^ (19 * (Nat.log 2 Q + 1)) := by
  rw [pow_mul']
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by norm_num) Q).le 19

theorem w692188 {Q : ℕ} (hQ : 16 ≤ Q) : 2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 ≤ Q ^ 50 := by
  have h1 : 2 ^ (Nat.log 2 Q + 1) ≤ 2 * Q := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have h2 : 2 ^ 39 ≤ Q ^ 12 := le_trans (by norm_num) (Nat.pow_le_pow_left hQ 12)
  have h3 : 2 * (19 * (Nat.log 2 Q + 1)) = (Nat.log 2 Q + 1) * 38 := by ring
  calc 2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 = (2 ^ (Nat.log 2 Q + 1)) ^ 38 * 2 := by
        rw [h3, pow_mul]
    _ ≤ (2 * Q) ^ 38 * 2 := Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left h1 38)
    _ = 2 ^ 39 * Q ^ 38 := by ring
    _ ≤ Q ^ 12 * Q ^ 38 := Nat.mul_le_mul_right _ h2
    _ = Q ^ 50 := by ring

theorem w571290 {Q : ℕ} (hQ : 1 ≤ Q) : 2 * (19 * (Nat.log 2 Q + 1)) ≤ 38 * Q := by
  have h : Nat.log 2 Q < Q := (w639521 _).trans_le (Nat.pow_log_le_self 2 (by omega))
  omega

theorem w278629 : w192270 := by
  intro w763812 w223887 w680446 w187365 w706993 A d n ι _ _ K dep τ hN hS R q m hG
  unfold w761396
  intro y e w160648 he w353155
  have hML : w328699 K := w223887 K hN
  obtain ⟨w656390, -, -⟩ := w680446 K dep τ hN hS R q m hG
  obtain ⟨g, hoff, hdist⟩ := w656390
  obtain ⟨-, -, -, -, w291245, -, -, w631545, -⟩ := w763812.w946033
  have w350212 : v234420.v735472 K.S R.I (g • y) e ((K.Q : ℝ) ^ 10 * K.μ + 1) := by
    have h := w631545 K.S R.I R.F g⁻¹ y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) 1 w353155
      (w187365 K dep τ hN hS R q m g hoff)
    rwa [inv_inv] at h
  have w578897 := w943139 K.Q
  have w053627 := w692188 (le_trans (by norm_num) hN.w118401)
  have w809222 := w571290 (le_trans (by norm_num) hN.w118401)
  generalize 19 * (Nat.log 2 K.Q + 1) = k at w578897 w053627 w809222
  have w215903 : (K.Q : ℝ) ^ 19 ≤ 2 ^ k := by exact_mod_cast w578897
  have w396551 : (2 : ℝ) ^ (2 * k) * 2 ≤ (K.Q : ℝ) ^ 50 := by exact_mod_cast w053627
  have w471488 : ((2 * k : ℕ) : ℝ) ≤ 38 * K.Q := by exact_mod_cast w809222
  have w977415 : Real.sqrt 2 ^ (2 * k) = 2 ^ k := by
    rw [pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have w975856 := hML.mv g y w160648.1
  have w409663 : K.w698470 (g • y) := w975856.2.2.2.2 w160648
  have hY : 0 ≤ w225675 y.w219048 := w603083 _
  have w907243 : 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.S.w392597 :=
    calc 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 50 * (K.Q ^ 10 * K.ρ) :=
          Nat.mul_le_mul_right _ ((le_mul_of_one_le_right (Nat.zero_le _) (by norm_num)).trans w053627)
      _ = K.Q ^ 60 * K.ρ := by ring
      _ ≤ K.S.w392597 := hN.low.1
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.w886673
  have hX : K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left hN.w578368.le (one_le_mul_of_one_le_of_one_le (hN.v523752 10) hρ)
  have hc : 2 * K.S.c₀ * (K.S.w392597 : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    ((hN.w894435.trans (div_le_self hN.w705503.le (hN.v523752 60))).trans hN.low.2.2.1).trans hX
  have w866059 : (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + 2 * K.S.c₀ * (K.S.w392597 : ℝ) ^ 2) ≤ K.S.w806956 :=
    calc (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + 2 * K.S.c₀ * (K.S.w392597 : ℝ) ^ 2)
        ≤ (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + (K.Q : ℝ) ^ 10 * K.ρ * K.D₀) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ((2 : ℝ) ^ (2 * k) * 2) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 50 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) :=
          mul_le_mul_of_nonneg_right w396551 (by linarith [hN.w578368])
      _ = (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ := by ring
      _ ≤ K.S.w806956 := hN.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + 2 * ((2 * k : ℕ) : ℝ) * K.S.w456622 < K.S.W.card := by
    apply hN.w259079
    have e1 : (K.Q : ℝ) ^ 10 + 1 + 76 * K.Q ≤ (K.Q : ℝ) ^ 60 := by
      have a1 := hN.w189020 (i := 1) (j := 10) (by norm_num)
      have a2 := hN.w189020 (i := 10) (j := 60) (by norm_num)
      have a3 := hN.v523752 10
      rw [pow_one] at a1
      linarith [hN.w955518]
    have e2 : 2 * ((2 * k : ℕ) : ℝ) * K.S.w456622 ≤ 2 * (38 * K.Q) * K.μ :=
      mul_le_mul (by linarith) hN.w456622.2.1 hN.w456622.1 (by positivity)
    have w694113 := mul_le_mul_of_nonneg_right e1 hN.w837146
    linarith [hN.w284973]
  have ha : 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J :=
    mul_nonneg (mul_nonneg (hN.w654653 8).le hN.w885716.le) hN.w705503.le
  have ha' : 0 ≤ K.w485201 60 * K.J := mul_nonneg (hN.w317451 60).le hN.w705503.le
  have hμ : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.w705503.le (hN.w654653 60).le
  have main : -w781854 d q (R.v749107 q m) (g • y) ≤
      ((K.Q : ℝ) ^ 8 * K.lam * K.J / Real.sqrt 2 ^ (2 * k) + 2 * (K.w485201 60 * K.J)) * w225675 (g • y).w219048 +
        4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.w485201 60 * K.J)) * (e + K.S.v159054) +
        K.J / (K.Q : ℝ) ^ 60 :=
    w291245 K.S R.I _ _ _ _ (w706993 K dep τ hN hS R q m hG) ha ha' hμ hN.w456622.1 (2 * k) (g • y)
      (K.Q ^ 10 * K.ρ) _ e _ w409663.1 w409663.2.1 w409663.2.2 w907243 w866059 w350212 he hcard
  rw [w977415, w975856.2.1] at main
  have hvol : (A.pl q).w907786 (R.v749107 q m) = 0 := ((A.pl q).w453492 ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.y₀)).2.1
  have w707154 : (A.pl q).w907786 (g • R.v749107 q m) = 0 := (A.w713460 q g _).1.trans hvol
  have w857782 : w781854 d q (g • R.v749107 q m) (g • y) = w781854 d q (R.v749107 q m) y :=
    (w763812.exact.t1 A d q g (R.v749107 q m)).2.2.1 y w160648.1
  have w944431 := (w763812.exact.t2 A d q (g • R.v749107 q m) (R.v749107 q m) w707154 hvol).2.1 (g • y)
  rw [w975856.2.1] at w944431
  have w463900 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have w874352 : (m : ℝ) * Real.log (q : ℕ) ≤ K.L := hG.hi.trans (by linarith [hN.w846178.1])
  have w649543 : K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * K.w485201 11 * K.J := by
    have h1 := v479324.w306008.w905924 (K := K) 0
    have h2 := hN.w576254 (a := 2) (i := 11) (j := 13) rfl
    rw [v479324.w306008.w962076] at h1
    calc K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
      _ = 2 * ((K.Q : ℝ) ^ 2 * K.w485201 13) * K.J := by rw [h1]; ring
      _ = 2 * K.w485201 11 * K.J := by rw [h2]
  have w399197 : Real.log (q : ℕ) * (w225675 y.w219048 * dist (g • R.v749107 q m) (R.v749107 q m)) ≤ 2 * K.w485201 11 * K.J * w225675 y.w219048 :=
    calc Real.log (q : ℕ) * (w225675 y.w219048 * dist (g • R.v749107 q m) (R.v749107 q m))
        ≤ Real.log (q : ℕ) * (w225675 y.w219048 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hY) w463900
      _ = ((m : ℝ) * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.lam) * w225675 y.w219048 := by ring
      _ ≤ K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) * w225675 y.w219048 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w874352
            (mul_nonneg (by positivity) hN.w885716.le)) hY
      _ = 2 * K.w485201 11 * K.J * w225675 y.w219048 := by rw [w649543]
  have s1 : -w781854 d q (R.v749107 q m) y ≤ -w781854 d q (R.v749107 q m) (g • y) + 2 * K.w485201 11 * K.J * w225675 y.w219048 := by
    have := (abs_le.1 w944431).1
    rw [w857782] at this
    linarith
  have w307765 : (K.Q : ℝ) ≠ 0 := hN.w955518.ne'
  have c0 : (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 ^ k ≤ K.w485201 11 * K.J :=
    calc (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 ^ k ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / (K.Q : ℝ) ^ 19 :=
          div_le_div_of_nonneg_left ha (hN.w654653 19) w215903
      _ = K.w485201 11 * K.J := by
          rw [v479324.w306008.w759747]
          field_simp
  have c1 : ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2 ^ k + 2 * (K.w485201 60 * K.J) + 2 * K.w485201 11 * K.J) * w225675 y.w219048 ≤
      K.w485201 10 * K.J * w225675 y.w219048 := by
    apply mul_le_mul_of_nonneg_right _ hY
    have a1 := hN.w059576 (i := 11) (j := 60) (by norm_num)
    have a2 := hN.w059576 (i := 10) (j := 11) (by norm_num)
    have a3 : K.w485201 60 * K.J ≤ K.w485201 11 * K.J := mul_le_mul_of_nonneg_right (hN.w841343 (by norm_num)) hN.w705503.le
    have w560602 : 100 * (K.w485201 11 * K.J) ≤ K.w485201 10 * K.J := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right a2 hN.w705503.le
    have w531508 := hN.w317451 11
    nlinarith [hN.w705503]
  have hB : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.w485201 60 * K.J)) ≤
      (K.Q : ℝ) ^ 11 * K.lam * K.J := by
    have hP : 0 < K.lam * K.J := mul_pos hN.w885716 hN.w705503
    have w747348 : (K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.w485201 60 * K.J) ≤ 3 * (K.Q : ℝ) ^ 8 * (K.lam * K.J) := by
      have f1 : K.w485201 60 ≤ K.lam := (hN.w841343 (Nat.zero_le 60)).trans_eq v479324.w306008.w962076
      have f2 : K.w485201 60 * K.J ≤ K.lam * K.J := mul_le_mul_of_nonneg_right f1 hN.w705503.le
      have w207706 : K.lam * K.J ≤ (K.Q : ℝ) ^ 8 * (K.lam * K.J) := le_mul_of_one_le_left hP.le (hN.v523752 8)
      linarith
    have w583709 : 4 * ((2 * k : ℕ) : ℝ) ≤ 152 * K.Q := by linarith
    have w462446 : 456 * (K.Q : ℝ) ^ 9 ≤ (K.Q : ℝ) ^ 11 := by
      have g1 := hN.w189020 (i := 9) (j := 10) (by norm_num)
      have g2 := hN.w189020 (i := 10) (j := 11) (by norm_num)
      have w731638 := hN.w654653 9
      linarith
    calc 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.w485201 60 * K.J))
        ≤ (152 * K.Q) * (3 * (K.Q : ℝ) ^ 8 * (K.lam * K.J)) :=
          mul_le_mul w583709 w747348 (by positivity) (by positivity)
      _ = 456 * (K.Q : ℝ) ^ 9 * (K.lam * K.J) := by ring
      _ ≤ (K.Q : ℝ) ^ 11 * (K.lam * K.J) := mul_le_mul_of_nonneg_right w462446 hP.le
      _ = (K.Q : ℝ) ^ 11 * K.lam * K.J := by ring
  have hB0 : 0 ≤ 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.w485201 60 * K.J)) := by positivity
  have c2 := mul_le_mul_of_nonneg_right hB he
  have w915672 : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.w485201 60 * K.J)) * K.S.v159054 ≤ K.w485201 49 * K.J :=
    calc 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.w485201 60 * K.J)) * K.S.v159054
        ≤ 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.w485201 60 * K.J)) * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left hN.tr.1 hB0
      _ ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right hB (by positivity)
      _ = K.w485201 49 * K.J := by
          rw [v479324.w306008.w759747]
          field_simp
  have w905775 : K.w485201 49 * K.J + K.J / (K.Q : ℝ) ^ 60 ≤ K.w485201 40 * K.J := by
    have f1 : K.J / (K.Q : ℝ) ^ 60 ≤ K.w485201 60 * K.J := by
      rw [v479324.w306008.w759747, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hN.w705503.le hN.w582702) (hN.w654653 60).le
    have f2 : K.w485201 49 * K.J ≤ K.w485201 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.w841343 (by norm_num)) hN.w705503.le
    have w207706 : K.w485201 60 * K.J ≤ K.w485201 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.w841343 (by norm_num)) hN.w705503.le
    have w816711 : 100 * (K.w485201 41 * K.J) ≤ K.w485201 40 * K.J := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hN.w059576 (by norm_num)) hN.w705503.le
    have w337210 : 0 ≤ K.w485201 41 * K.J := mul_nonneg (hN.w317451 41).le hN.w705503.le
    linarith
  linarith [main, s1, c1, c2, w915672, w905775]

end w439130.E.w816080
