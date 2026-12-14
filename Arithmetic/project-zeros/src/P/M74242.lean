module

public import P.M48366
public import P.M08298
public import P.M84415
public import P.M69737

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

theorem w875856 (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : w841544 sc) (w008289 : w.w514595 sc Q a)
    (w952795 : w.w514595 sc Q b) (w168164 : w.w514595 sc Q (a + b))
    (w917306 : w.w514595 sc Q ((1 / 2 : ℝ≥0) • (a + b))) {w496768 : w551197 w sc q ((1 / 2 : ℝ≥0) • (a + b))}
    (w677158 : w464626 w496768)
    (w029261 : w.w514595 sc Q ((1 / 2 : ℝ≥0) • ((a + b) + a))) {w730114 : w551197 w sc q ((1 / 2 : ℝ≥0) • ((a + b) + a))}
    (w105318 : w464626 w730114)
    (w592241 : w.w514595 sc Q ((1 / 2 : ℝ≥0) • ((a + b) + b))) {w250128 : w551197 w sc q ((1 / 2 : ℝ≥0) • ((a + b) + b))}
    (w013596 : w464626 w250128) {w821149 : w551197 w sc q a} {w154145 : w551197 w sc q b}
    {w170672 : w551197 w sc q (a + b)} (ha : w464626 w821149) (hb : w464626 w154145) (hab : w464626 w170672) :
    w623087 (add w821149.tow889322 w154145.tow889322) w170672.tow889322 (v670591 sc 2) := by
  unfold w920300.v477383.w623087
  intro X hX
  show dist (w821149.Y X ⊞₂ w154145.Y X) (w170672.Y X) ≤ v670591 sc 2
  have w102513 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by positivity) w102513
  have w170127 := w147576.w227369 w008289.w321324.1 w008289.w321324.1 w008289.le_one w008289.le_one w008289.supp
  have w868484 := w147576.w227369 w008289.w321324.1 w952795.w321324.1 w008289.le_one w952795.le_one w008289.supp
  have w671917 := w147576.w227369 w952795.w321324.1 w008289.w321324.1 w952795.le_one w008289.le_one w952795.supp
  have w434517 := w147576.w227369 w952795.w321324.1 w952795.w321324.1 w952795.le_one w952795.le_one w952795.supp
  have w337253 := w147576.w227369 w168164.w321324.1 w008289.w321324.1 w168164.le_one w008289.le_one w168164.supp
  have w653717 := w147576.w227369 w168164.w321324.1 w952795.w321324.1 w168164.le_one w952795.le_one w168164.supp
  have w505122 : w081091 sc.n (a + b) a = w081091 sc.n a a + w081091 sc.n a b := by
    rw [w147576.w446164, w147576.w629337 _ _ _ _ w170127 w868484]
  have w714258 : w081091 sc.n (a + b) b = w081091 sc.n a b + w081091 sc.n b b := by
    rw [w147576.w446164, w147576.w629337 _ _ _ _ w671917 w434517, w147576.w446164 sc.n b a]
  have w571549 : w081091 sc.n (a + b) (a + b) =
      w081091 sc.n a a + 2 * w081091 sc.n a b + w081091 sc.n b b := by
    rw [w147576.w629337 _ _ _ _ w337253 w653717, w505122, w714258]
    ring
  have h1 := w703840 hQ w869645 hT w008289 w952795 w917306 w677158 ha hb hX
  have h2 := w703840 hQ w869645 hT w168164 w008289 w029261 w105318 hab ha hX
  have h3 := w703840 hQ w869645 hT w168164 w952795 w592241 w013596 hab hb hX
  rw [w505122] at h2
  rw [w714258] at h3
  have n1 := ha.w803044 X hX
  have w570428 := hb.w803044 X hX
  have w074350 := hab.w803044 X hX
  rw [w571549] at w074350
  have key := w147576.w284132 (u := w821149.Y X) (v := w154145.Y X) (z := w170672.Y X) (η := 1 / sc.T)
    (δ := v670591 sc 2 ^ 2 / 100) (A := w081091 sc.n a a) (B := w081091 sc.n b b) (C := w081091 sc.n a b)
    (by linarith [(abs_le.mp n1).2]) (by linarith [(abs_le.mp w570428).2]) (by linarith [(abs_le.mp w074350).2])
    (by linarith [(abs_le.mp h1).2]) (by linarith [(abs_le.mp h2).1]) (by linarith [(abs_le.mp h3).1])
  have w798747 : (10 : ℝ) ^ 18 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have w348468 : 0 < sc.T := by linarith [show (0 : ℝ) < 10 ^ 18 by positivity]
  have hu0 : 0 < sc.T ^ (-(1 / 9 : ℝ)) := Real.rpow_pos_of_pos w348468 _
  have w746734 : (sc.T ^ (-(1 / 9 : ℝ))) ^ 9 = 1 / sc.T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul w348468.le]
    norm_num [Real.rpow_neg_one]
  have w441559 : v670591 sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by
    unfold v670591
    norm_num
  have hu1 : sc.T ^ (-(1 / 9 : ℝ)) ≤ 1 / 100 := by
    refine (pow_le_pow_iff_left₀ hu0.le (by norm_num) (by norm_num : (9 : ℕ) ≠ 0)).1 ?_
    rw [w746734, div_le_iff₀ w348468]
    nlinarith
  have hsq : dist (w821149.Y X ⊞₂ w154145.Y X) (w170672.Y X) ^ 2 ≤ v670591 sc 2 ^ 2 := by
    refine key.trans ?_
    rw [← w746734, w441559]
    set u := sc.T ^ (-(1 / 9 : ℝ))
    have h7 : u ^ 7 ≤ 1 / 100 :=
      le_trans (pow_le_of_le_one hu0.le (by linarith) (by norm_num)) hu1
    have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
    nlinarith [mul_le_mul_of_nonneg_left h7 hu2]
  exact (pow_le_pow_iff_left₀ dist_nonneg (by rw [w441559]; positivity) two_ne_zero).1 hsq

end w920300.w648824
