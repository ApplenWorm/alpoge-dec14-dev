module

public import P.M48366
public import P.M08298
public import P.M30703
public import P.M14974

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section


namespace w920300.w648824

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w740293

variable {w : w883580.w178017} {sc : w816080} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

set_option maxHeartbeats 800000 in
theorem w703840 (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : w841544 sc) (w008289 : w.w514595 sc Q a)
    (w952795 : w.w514595 sc Q b)
    (w019837 : w.w514595 sc Q ((1 / 2 : ℝ≥0) • (a + b))) {w872185 : w551197 w sc q ((1 / 2 : ℝ≥0) • (a + b))} (w124710 : w464626 w872185)
    {ζ : w551197 w sc q a} {ζ' : w551197 w sc q b} (hζ : w464626 ζ) (hζ' : w464626 ζ')
    {X : w131897 → ZMod q} (hX : w369767 X) : |w530770 (ζ.Y X) (ζ'.Y X) - w081091 sc.n a b| ≤ v670591 sc 2 ^ 2 / 100 := by
  classical
  obtain ⟨w404670, w981415, he⟩ := hT
  have w318966 := sc.w487912
  have w735590 : 0 < sc.T := lt_of_lt_of_le (by norm_num) w318966
  have w857782 : 1 ≤ sc.T := le_trans (by norm_num) w318966
  obtain ⟨S, w677583⟩ : ∃ S : ℝ, S = sc.T ^ (1 / 1000 : ℝ) := ⟨_, rfl⟩
  obtain ⟨t, w709570⟩ : ∃ t : ℝ, t = sc.T ^ (-(1 / 4) : ℝ) := ⟨_, rfl⟩
  have w383785 : (10 : ℝ) ^ 5 ≤ S := by
    have h1 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) w404670 (by norm_num)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = (10 : ℝ) ^ 5 := by
      rw [← Real.rpow_natCast (10 : ℝ) 5000, ← Real.rpow_mul (by norm_num),
        show ((5000 : ℕ) : ℝ) * (1 / 1000) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [w677583]; linarith
  have hS1 : 1 ≤ S := le_trans (by norm_num) w383785
  have w319785 : (1600 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (1600 : ℝ) ≤ 10 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num))) w404670
  clear w404670
  have w707643 : S ≤ S ^ 2 := by nlinarith
  have hsq : ∀ r : ℝ, 0 ≤ r → r ^ 2 ≤ S + 1 → r ≤ 2 * S := fun r hr h => by
    rcases le_or_gt r (2 * S) with h' | hc
    · exact h'
    · exfalso
      linarith only [mul_lt_mul' hc.le hc (by linarith : (0 : ℝ) ≤ 2 * S) (by linarith : (0 : ℝ) < r), h, hS1, w707643]
  have w962639 : S ^ 2 ≤ sc.T := by
    rw [w677583, ← Real.rpow_two, ← Real.rpow_mul w735590.le]
    calc sc.T ^ (1 / 1000 * 2 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have w846707 : 0 < t := by rw [w709570]; exact Real.rpow_pos_of_pos w735590 _
  have w038255 : t ≤ 1 := by rw [w709570]; exact Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num)
  have w404545 : sc.T⁻¹ = t ^ 4 := by
    rw [w709570, ← Real.rpow_natCast, ← Real.rpow_mul w735590.le,
      show (-(1 / 4 : ℝ)) * ((4 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have w133930 : 1 / sc.T = t ^ 4 := by rw [one_div, w404545]
  have w654578 : t ^ 4 ≤ t ^ 2 := pow_le_pow_of_le_one w846707.le w038255 (by norm_num)
  have w342257 : t ^ 2 ≤ t := by nlinarith
  have w558709 : t ^ 4 ≤ 1 := by linarith
  have w365563 : Real.log Q ≤ S := by rw [w677583]; exact w869645
  have w109726 : 2 * S ≤ S ^ 2 := by nlinarith
  have w119461 : Real.log Q ≤ sc.T / 2 := by linarith
  have w576577 : sc.n * Real.log sc.Y ≤ S := by rw [w677583]; exact w981415
  have w251178 : 100 * sc.e * sc.T ≤ t ^ 4 ∧ 1600 * (sc.e * sc.T) ≤ (sc.T ^ 2)⁻¹ := by
    have w462571 : sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ := by
      rw [Real.rpow_neg w735590.le]; norm_cast
    have h1 : sc.e * sc.T ≤ (sc.T ^ 20)⁻¹ * sc.T :=
      mul_le_mul_of_nonneg_right (he.trans w462571.le) w735590.le
    have w164070 : (sc.T ^ 20)⁻¹ * sc.T = (sc.T ^ 19)⁻¹ := by field_simp
    have hp : 1600 * sc.T ^ 2 ≤ sc.T ^ 19 := by
      have : sc.T ≤ sc.T ^ 17 := le_self_pow₀ w857782 (by norm_num)
      calc 1600 * sc.T ^ 2 ≤ sc.T ^ 17 * sc.T ^ 2 := by gcongr; linarith
        _ = sc.T ^ 19 := by ring
    have h2 : 1600 * (sc.T ^ 19)⁻¹ ≤ (sc.T ^ 2)⁻¹ := by
      rw [show (1600 : ℝ) * (sc.T ^ 19)⁻¹ = 1600 / sc.T ^ 19 by ring, show (sc.T ^ 2)⁻¹ = 1 / sc.T ^ 2 by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h3 : (sc.T ^ 2)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ w735590 (by nlinarith)
    rw [w164070] at h1
    have w939379 : 0 ≤ sc.e * sc.T := mul_nonneg sc.w126749.le w735590.le
    constructor <;> linarith
  obtain ⟨w715732, w212058⟩ := w251178
  obtain ⟨B, w955620, hBX⟩ := w080701.w264918 (ZMod Q) hX.1
  have w286148 : w369767 (fun o => (B o, X o)) := w250976.2 ⟨w955620, hX, hBX⟩
  have hB' : w369767 (v156606 B (w136914 X)) := by
    have h := Indep.w381272 w955620 hBX fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q)
    exact h.1
  have w222776 : Loc B := w955620.1
  have w804405 : w521195 (w851296 w.A.tow058570 B) := w386961 w222776
  have hFf : v050344 B (w851296 w.A.tow058570 B) := w866599 w222776
  have hH : w225675 (w851296 w.A.tow058570 B) ^ 2 = Real.log Q := by
    rw [w761826 w222776, w369767.H w955620, ZMod.card]
  have w576170 : ∀ p : w.A.M.F, v050344 X p → w530770 p (w851296 w.A.tow058570 B) = 0 := fun p hp => by
    have h := w352282.w437832 hBX w804405 hFf (w549490 (w := w) X) hp
    rw [w360789, w468558] at h
    rw [w044525]; exact h
  have w929975 := ζ.cell Q hQ w119461 w008289 B X w286148
  have w010438 := ζ'.cell Q hQ w119461 w952795 B X w286148
  have w335936 := w872185.cell Q hQ w119461 w019837 B X w286148
  have fx : v050344 X (ζ.Y X) := ζ.fix X hX
  have w971534 : v050344 X (ζ'.Y X) := ζ'.fix X hX
  have w357546 : v050344 X (w872185.Y X) := w872185.fix X hX
  have n746359 := w008289.w099495 w hB'
  have w523663 := w952795.w099495 w hB'
  have w830720 := w019837.w099495 w hB'
  have w773620 := w008289.w366186 w w952795 hB'
  have w059436 := w008289.w366186 w w019837 hB'
  have iBM := w952795.w366186 w w019837 hB'
  have xA := hζ.w803044 X hX
  have w201393 := hζ'.w803044 X hX
  have mM := w124710.w803044 X hX
  have w129223 := (w741716 w008289 hB').trans w576577
  have w889255 := (w741716 w952795 hB').trans w576577
  have w285131 := (w741716 w019837 hB').trans w576577
  have I : ∀ {c d : ℕ → ℝ → ℝ≥0} (_ : w.w514595 sc Q c) (_ : w.w514595 sc Q d) (k : ℕ),
      Integrable (fun μ => (c k μ : ℝ) * d k μ / μ) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    fun w121925 w504786 k => w227369 w121925.w321324.1 w504786.w321324.1 w121925.le_one w504786.le_one w121925.supp k
  have w923506 := w772882 (n := sc.n) (I w008289 w008289) (I w008289 w952795)
  have w528698 := w772882 (n := sc.n) (I w952795 w008289) (I w952795 w952795)
  have w136570 := w772882 (n := sc.n) (I w019837 w008289) (I w019837 w952795)
  have w237037 := w446164 sc.n b a
  have w671706 := w446164 sc.n ((1 / 2 : ℝ≥0) • (a + b)) a
  have w936380 := w446164 sc.n ((1 / 2 : ℝ≥0) • (a + b)) b
  set F := w851296 w.A.tow058570 B with hF
  set u := w008289.Y (v156606 B (w136914 X)) with hu
  set v := w952795.Y (v156606 B (w136914 X)) with w573381
  set z := w019837.Y (v156606 B (w136914 X)) with hz
  set x := ζ.Y X with hx
  set y := ζ'.Y X with hy
  set w871141 := w872185.Y X with w171211
  rw [w133930] at xA w201393 mM
  have nu : w225675 u ≤ 2 * S := hsq _ (w603083 _) (by rw [abs_le] at n746359; linarith only [n746359.2, w129223, w715732, w558709])
  have w733006 : w225675 v ≤ 2 * S := hsq _ (w603083 _) (by rw [abs_le] at w523663; linarith only [w523663.2, w889255, w715732, w558709])
  have nz : w225675 z ≤ 2 * S := hsq _ (w603083 _) (by rw [abs_le] at w830720; linarith only [w830720.2, w285131, w715732, w558709])
  have w733626 : w225675 x ≤ 2 * S := hsq _ (w603083 _) (by rw [abs_le] at xA; linarith only [xA.2, w129223, w558709])
  have ny : w225675 y ≤ 2 * S := hsq _ (w603083 _) (by rw [abs_le] at w201393; linarith only [w201393.2, w889255, w558709])
  have nm : w225675 w871141 ≤ 2 * S := hsq _ (w603083 _) (by rw [abs_le] at mM; linarith only [mM.2, w285131, w558709])
  have w824006 : w225675 F ≤ 2 * S := hsq _ (w603083 _) (by rw [hH]; linarith only [w365563])
  have hSt : t ^ 4 ≤ S * t ^ 4 := le_mul_of_one_le_left (by positivity) hS1
  have w780036 : ∀ j c : w.A.M.F, v050344 X c → dist (j ⊞₂ F) (c ⊞₂ F) ≤ 1 / sc.T → w225675 j ≤ 2 * S →
      w225675 c ≤ 2 * S → |w225675 j ^ 2 - w225675 c ^ 2| ≤ 2 * t ^ 4 → |w530770 j F| ≤ 5 * S * t ^ 4 := by
    intro j c w249014 d1 hj hc hq
    rw [w133930] at d1
    have h := w483147 j c F (w576170 c w249014)
    have s1 : w225675 (j ⊞₂ F) + w225675 (c ⊞₂ F) ≤ 8 * S := by
      have := w289568 j F; have := w289568 c F; linarith
    have p1 : dist (j ⊞₂ F) (c ⊞₂ F) * (w225675 (j ⊞₂ F) + w225675 (c ⊞₂ F)) ≤ t ^ 4 * (8 * S) :=
      mul_le_mul d1 s1 (add_nonneg (w603083 _) (w603083 _)) (by positivity)
    calc |w530770 j F| ≤ _ := h
      _ ≤ (t ^ 4 * (8 * S) + 2 * t ^ 4) / 2 := by gcongr
      _ ≤ 5 * S * t ^ 4 := by linarith only [hSt]
  have hα := w780036 u x fx w929975 nu w733626 (by
    rw [abs_le] at n746359 xA ⊢; constructor <;> linarith only [n746359.1, n746359.2, xA.1, xA.2, w715732])
  have hβ := w780036 v y w971534 w010438 w733006 ny (by
    rw [abs_le] at w523663 w201393 ⊢; constructor <;> linarith only [w523663.1, w523663.2, w201393.1, w201393.2, w715732])
  have hμ := w780036 z w871141 w357546 w335936 nz nm (by
    rw [abs_le] at w830720 mM ⊢; constructor <;> linarith only [w830720.1, w830720.2, mM.1, mM.2, w715732])
  have hmid : dist (u ⊞₂ v) ((2 : ℝ≥0) • z) ^ 2 ≤ 1600 * (sc.e * sc.T) := by
    have e1 : w225675 ((2 : ℝ≥0) • z) ^ 2 = 4 * w225675 z ^ 2 := by rw [w889675]; push_cast; ring
    have e2 : w530770 (u ⊞₂ v) ((2 : ℝ≥0) • z) = 2 * w530770 z (u ⊞₂ v) := by
      rw [w659468, w044525 (u ⊞₂ v) z]; push_cast; ring
    have ib := w828581 z u v
    have c1 := w044525 z u
    have c2 := w044525 z v
    have n1 := w909958 u v
    rw [v758105, e1, e2, n1]
    rw [abs_le] at n746359 w523663 w830720 w773620 w059436 iBM
    linarith only [n746359.1, n746359.2, w523663.1, w523663.2, w830720.1, w830720.2, w773620.1, w773620.2, w059436.1, w059436.2, iBM.1, iBM.2, ib, c1, c2,
      w923506, w528698, w136570, w237037, w671706, w936380]
  have w621097 : dist (u ⊞₂ v) ((2 : ℝ≥0) • z) ≤ sc.T⁻¹ := by
    have h : dist (u ⊞₂ v) ((2 : ℝ≥0) • z) ^ 2 ≤ sc.T⁻¹ ^ 2 := by rw [inv_pow]; linarith only [hmid, w212058]
    exact (pow_le_pow_iff_left₀ dist_nonneg (inv_nonneg.2 w735590.le) two_ne_zero).1 h
  have hγ : |w530770 (u ⊞₂ v) F - 2 * w530770 z F| ≤ 2 * S * t ^ 4 := by
    have h := w366186 F (u ⊞₂ v) ((2 : ℝ≥0) • z)
    rw [w044525 F (u ⊞₂ v), w044525 F ((2 : ℝ≥0) • z), w126598] at h
    push_cast at h
    calc _ ≤ w225675 F * dist (u ⊞₂ v) ((2 : ℝ≥0) • z) := h
      _ ≤ 2 * S * t ^ 4 := by rw [← w404545]; exact mul_le_mul w824006 w621097 dist_nonneg (by linarith)
  have w522544 : w530770 (u ⊞₂ v) F - w530770 u F - w530770 v F ≤ 25 * S * t ^ 4 := by
    rw [abs_le] at hγ hα hβ hμ
    linarith only [hγ.1, hγ.2, hα.1, hβ.1, hμ.1, hμ.2]
  have w673276 := w512896 u v F nu w733006 w824006 w522544
  have w134881 := w512896 x y F w733626 ny w824006 (δ := 0) (by
    rw [w576170 x fx, w576170 y w971534, w576170 (x ⊞₂ y) (w849039.w005887 fx w971534)]; norm_num)
  simp only [mul_zero, Real.sqrt_zero, add_zero] at w134881
  have w492105 : dist (y ⊞₂ F) (v ⊞₂ F) ≤ t ^ 4 := by rw [dist_comm, ← w133930]; exact w010438
  have dX : dist (x ⊞₂ F) (u ⊞₂ F) ≤ t ^ 4 := by rw [dist_comm, ← w133930]; exact w929975
  have t1 := w366186 (x ⊞₂ F) (y ⊞₂ F) (v ⊞₂ F)
  have t2 := w366186 (v ⊞₂ F) (x ⊞₂ F) (u ⊞₂ F)
  have w974855 : w225675 (x ⊞₂ F) ≤ 4 * S := by have := w289568 x F; linarith
  have w899990 : w225675 (v ⊞₂ F) ≤ 4 * S := by have := w289568 v F; linarith
  have p1 : w225675 (x ⊞₂ F) * dist (y ⊞₂ F) (v ⊞₂ F) ≤ 4 * S * t ^ 4 :=
    mul_le_mul w974855 w492105 dist_nonneg (by linarith)
  have p2 : w225675 (v ⊞₂ F) * dist (x ⊞₂ F) (u ⊞₂ F) ≤ 4 * S * t ^ 4 :=
    mul_le_mul w899990 dX dist_nonneg (by linarith)
  have c1 := w044525 (x ⊞₂ F) (v ⊞₂ F)
  have c2 := w044525 (v ⊞₂ F) (u ⊞₂ F)
  have r1 : √(2 * (25 * S * t ^ 4)) ≤ 8 * S * t ^ 2 := by
    rw [show 8 * S * t ^ 2 = √((8 * S * t ^ 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by linarith only [mul_le_mul_of_nonneg_right w707643 (by positivity : (0 : ℝ) ≤ t ^ 4), (by positivity : (0 : ℝ) ≤ S ^ 2 * t ^ 4)])
  have hA1 : S * t ^ 4 ≤ S ^ 2 * t ^ 2 := mul_le_mul w707643 w654578 (by positivity) (by positivity)
  have hA2 : S ^ 2 * t ^ 2 ≤ S ^ 2 * t := mul_le_mul_of_nonneg_left w342257 (by positivity)
  have w087246 : 2 * S * √(2 * (25 * S * t ^ 4)) ≤ 16 * S ^ 2 * t ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left r1 (by positivity : (0 : ℝ) ≤ 2 * S)]
  have r2 : 25 * S * t ^ 4 + 2 * S * √(2 * (25 * S * t ^ 4)) ≤ 41 * S ^ 2 * t ^ 2 := by linarith only [w087246, hA1]
  have w080042 : √(2 * (25 * S * t ^ 4 + 2 * S * √(2 * (25 * S * t ^ 4)))) ≤ 10 * S * t := by
    rw [show 10 * S * t = √((10 * S * t) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by linarith only [r2, sq_nonneg (S * t)])
  have w105579 : 3 * (2 * S) * √(2 * (25 * S * t ^ 4)) ≤ 48 * S ^ 2 * t ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left r1 (by positivity : (0 : ℝ) ≤ 6 * S)]
  have w358612 : 4 * (2 * S) * √(2 * (25 * S * t ^ 4 + 2 * S * √(2 * (25 * S * t ^ 4)))) ≤ 80 * S ^ 2 * t := by
    linarith only [mul_le_mul_of_nonneg_left w080042 (by positivity : (0 : ℝ) ≤ 8 * S)]
  have fin : 25000 * (S ^ 2 * t) ≤ v670591 sc 2 ^ 2 := by
    have w806377 : S ^ 2 * t = sc.T ^ ((1 / 1000 : ℝ) * 2 + -(1 / 4)) := by
      rw [Real.rpow_add w735590, Real.rpow_mul w735590.le, Real.rpow_two, w677583, w709570]
    have w038366 : v670591 sc 2 ^ 2 = sc.T ^ ((1 / 1000 : ℝ) * 2 + -(1 / 4)) * sc.T ^ (29 / 1125 : ℝ) := by
      unfold v670591
      rw [← Real.rpow_add w735590, ← Real.rpow_two, ← Real.rpow_mul w735590.le]
      congr 1
      norm_num
    have w846214 : S ≤ sc.T ^ (29 / 1125 : ℝ) := by
      rw [w677583]; exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    rw [w038366, ← w806377]
    have h0 : 0 ≤ S ^ 2 * t := by positivity
    have w429335 : (25000 : ℝ) ≤ S := le_trans (by norm_num) w383785
    linarith only [mul_le_mul_of_nonneg_left w846214 h0, mul_le_mul_of_nonneg_left w429335 h0]
  have hx0 := w576170 x fx
  have hy0 := w576170 y w971534
  rw [abs_le] at w673276 w134881 w773620 hα hβ t1 t2 ⊢
  constructor <;> linarith only [w673276.1, w673276.2, w134881.1, w134881.2, w773620.1, w773620.2, hα.1, hα.2, hβ.1, hβ.2, t1.1, t1.2,
    t2.1, t2.2, c1, c2, p1, p2, hx0, hy0, w715732, w087246, w105579, w358612, hA1, hA2, hSt, fin]

end w920300.w648824
