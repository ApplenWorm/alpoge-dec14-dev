module

public import P.M48366
public import P.M41967
public import P.M17583
public import P.M10356

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w423526

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017} {sc : w816080}

theorem w650363 (hT : w841544 sc) : 32 / sc.T ≤ v670591 sc 1 := by
  have w850987 : (10 : ℝ) ^ 3 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have w735590 : 0 < sc.T := lt_of_lt_of_le (by positivity) w850987
  obtain ⟨u, hu⟩ : ∃ u, u = sc.T ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ Real.rpow_pos_of_pos w735590 _
  have w752010 : u ≠ 0 := hu0.ne'
  have w000959 : sc.T = u ^ 3 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul w735590.le]; norm_num
  have w032394 : v670591 sc 1 = u⁻¹ := by
    unfold v670591; rw [pow_one, Real.rpow_neg w735590.le, ← hu]
  have w109153 : 10 ≤ u := by
    by_contra h
    push_neg at h
    have hlt : u ^ 3 < 10 ^ 3 := pow_lt_pow_left₀ h hu0.le (by norm_num)
    rw [w000959] at w850987
    exact (not_le.2 hlt) w850987
  rw [w032394, w000959, div_le_iff₀ (by positivity)]
  have h3 : u⁻¹ * u ^ 3 = u ^ 2 := by field_simp
  rw [h3]
  nlinarith

theorem w637710 {π L x : ℝ} (h0 : 0 ≤ π) (hx : 0 < x) (hx1 : x ≤ 1 / 100) (hπ : π ≤ x ^ 4)
    (hL : π * L ≤ x ^ 2) : Real.binEntropy π + π * L ≤ (2 * x) ^ 2 := by
  have w501123 : x ^ 4 ≤ 1 := pow_le_one₀ hx.le (by linarith)
  have hb := w423174 h0 (by linarith)
  have hr : π ^ ((3 : ℝ) / 4) ≤ x ^ 3 := by
    calc π ^ ((3 : ℝ) / 4) ≤ (x ^ 4) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h0 hπ (by norm_num)
      _ = x ^ 3 := by rw [← Real.rpow_natCast x 4, ← Real.rpow_mul hx.le]; norm_num
  have hx3 : x ^ 3 ≤ x ^ 2 := by
    have := mul_le_mul_of_nonneg_left (by linarith : x ≤ 1) (sq_nonneg x)
    nlinarith
  nlinarith

theorem w765808 (hT : w841544 sc) {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : ℕ → ℝ → ℝ≥0}
    (J : w.w514595 sc q a) (J' : w.w514595 sc q' a') (ha : ∀ m μ, a m μ ≤ a' m μ) {X : w131897 → ZMod q}
    {Y' : w131897 → ZMod q'} (hXY : w369767 (v908891 X Y')) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) :
    dist (J.Y (v156606 X (w136914 Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤ v670591 sc 1 := by
  obtain ⟨hX, hY, w001648⟩ := w250976.1 hXY
  have hX' : w369767 (v156606 X (w136914 Y')) :=
    (Indep.w381272 hX w001648 fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod q)).1
  have hτ : 0 < sc.τ := sc.w282656
  have w850987 : (10 : ℝ) ^ 3 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have he : 0 < sc.e := sc.w126749
  have he1 : sc.e ≤ 1 / 100 := sc.w424259
  have w190203 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have w363424 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have w216720 : (0 : ℝ) < sc.T ^ 4 := by positivity
  have w985840 : (q' : ℝ) / q ≤ (sc.T ^ 4)⁻¹ := by
    rw [div_le_iff₀ w190203, inv_mul_eq_div, le_div_iff₀ w216720]; exact hq
  have w971091 : sc.τ ≤ (sc.T ^ 4)⁻¹ := by
    have h1 : sc.τ ≤ sc.e ^ 4 / sc.T ^ 4 := by rw [← div_pow]; exact sc.w840497
    have h2 : sc.e ^ 4 ≤ 1 := pow_le_one₀ he.le (by linarith)
    calc sc.τ ≤ sc.e ^ 4 / sc.T ^ 4 := h1
      _ ≤ 1 / sc.T ^ 4 := by gcongr
      _ = (sc.T ^ 4)⁻¹ := one_div _
  have w114572 : 0 ≤ (sc.T ^ 4)⁻¹ := inv_nonneg.2 w216720.le
  obtain ⟨τ₀, w242663⟩ : ∃ τ₀ : ℝ, τ₀ = sc.τ / 10 + (sc.τ / 10 + sc.τ / 10 + (sc.T ^ 4)⁻¹) := ⟨_, rfl⟩
  have w647906 : 0 ≤ τ₀ := by rw [w242663]; positivity
  have w315988 : τ₀ ≤ 2 * (sc.T ^ 4)⁻¹ := by rw [w242663]; linarith
  have w133930 : (sc.T ^ 4)⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (le_trans w879478 (le_self_pow₀ (by linarith) (by norm_num)))
  have w016250 : τ₀ ≤ 1 / 2 := by linarith
  have w472331 : w176568 τ₀ sc.T ≤ 4 / sc.T := by
    have hx : (0 : ℝ) < 2 / sc.T := by positivity
    have hx1 : 2 / sc.T ≤ 1 / 100 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have w501123 : (2 / sc.T) ^ 4 = 16 * (sc.T ^ 4)⁻¹ := by rw [div_pow, div_eq_mul_inv]; norm_num
    have h4 : τ₀ * sc.T ^ 4 ≤ 2 := by
      have := mul_le_mul_of_nonneg_right w315988 w216720.le
      rwa [mul_assoc, inv_mul_cancel₀ w216720.ne', mul_one] at this
    have hL : τ₀ * sc.T ≤ (2 / sc.T) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have h5 : τ₀ * sc.T ^ 3 ≤ τ₀ * sc.T ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) w647906
      have e1 : τ₀ * sc.T * sc.T ^ 2 = τ₀ * sc.T ^ 3 := by ring
      rw [e1]; linarith
    have hb := w637710 w647906 hx hx1 (by rw [w501123]; linarith) hL
    unfold w176568
    rw [show 4 / sc.T = √((2 * (2 / sc.T)) ^ 2) by rw [Real.sqrt_sq (by positivity)]; ring]
    exact Real.sqrt_le_sqrt hb
  have w892596 : sc.ω.w953472 (1 / 2) fun P =>
      dist (w.A.w420401 P (J.Y (v156606 X (w136914 Y'))) ⊞₂ w.A.w420401 P (J'.Y Y'))
        (w.A.w420401 P (J.Y X) ⊞₂ w.A.w420401 P (J'.Y Y')) ≤ 4 * sc.e + 4 * w176568 τ₀ sc.T := by
    have n₁ : sc.ω.w953472 sc.e _ := J.names _ hX'
    have n₂ : sc.ω.w953472 sc.e _ := J.names X hX
    have n₃ : sc.ω.w953472 sc.e _ := J'.names Y' hY
    refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω (v052466.w953472.v873474 sc.ω n₁ n₂) n₃)
      (by linarith) ?_
    rintro P hP ⟨⟨h₁, h₂⟩, h₃⟩
    have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.w899016 P hP
    have w773064 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) w768970 _
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have w683593 : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 w768970) (Nat.cast_nonneg _)).trans sc.w746105
    obtain ⟨E, w614549, w004449, hE, w676859, hsum⟩ := w256455 hXY ((P : ℕ) ^ sc.n)
    obtain ⟨w904687, w532379, w952469⟩ := w250976.1 w004449
    have w125084 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ w190203]; push_cast; linarith only [w773064, J.hat]
    have w091341 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ w363424]; push_cast; linarith only [w773064, J'.hat]
    have w136210 : w369767 fun ω => E ω + w614549 ω := (Indep.w381272 w532379 w952469.symm fun c => Equiv.addLeft c).1
    obtain ⟨E₁, w371426⟩ := J.w624427 w hX' P hP
    have hpr := w239044.w652197 w371426 (⟨w136210, hsum⟩ : w239044 _ (fun ω => E ω + w614549 ω) (w136914 (v156606 X (w136914 Y'))))
    have hc := w.w358116 P J.w321324 J.le_one w371426.w405995 w136210 (τ₀ := τ₀)
      (hpr.trans (by rw [w242663]; linarith)) w016250 w683593
    have d₁ := h₁ E₁ (w239044.mono w371426 (by linarith))
    have d₂ := h₂ E ⟨w904687, by linarith⟩
    have d₃ := h₃ w614549 ⟨w532379, by linarith⟩
    have hcone : w.v439092 P sc.n a (fun ω => E ω + w614549 ω) ⊞₂ w.v439092 P sc.n a' w614549 =
        w.v439092 P sc.n a E ⊞₂ w.v439092 P sc.n a' w614549 := by
      simp only [w178017.v439092, dif_pos h7]
      rw [← (w.core P).w046540, ← (w.core P).w046540]
      congr 1
      have := w883580.Cone.w356145 (w.sys P h7) J.w321324 J'.w321324 0 (fun m μ _ => by simpa using ha m μ) 1 1 w004449
      simpa using this
    have d₁' : dist (w.A.w420401 P (J.Y (v156606 X (w136914 Y')))) (w.v439092 P sc.n a fun ω => E ω + w614549 ω) ≤
        sc.e + 4 * w176568 τ₀ sc.T := (dist_triangle _ _ _).trans (add_le_add d₁ hc)
    calc dist (w.A.w420401 P (J.Y (v156606 X (w136914 Y'))) ⊞₂ w.A.w420401 P (J'.Y Y'))
          (w.A.w420401 P (J.Y X) ⊞₂ w.A.w420401 P (J'.Y Y'))
        ≤ dist (w.A.w420401 P (J.Y (v156606 X (w136914 Y'))) ⊞₂ w.A.w420401 P (J'.Y Y'))
            (w.v439092 P sc.n a (fun ω => E ω + w614549 ω) ⊞₂ w.v439092 P sc.n a' w614549) +
          dist (w.v439092 P sc.n a (fun ω => E ω + w614549 ω) ⊞₂ w.v439092 P sc.n a' w614549)
            (w.A.w420401 P (J.Y X) ⊞₂ w.A.w420401 P (J'.Y Y')) := dist_triangle _ _ _
      _ ≤ ((sc.e + 4 * w176568 τ₀ sc.T) + sc.e) + (sc.e + sc.e) := by
          refine add_le_add (le_trans (w933315 _ _ _ _) (add_le_add d₁' d₃)) ?_
          rw [hcone]
          refine le_trans (w933315 _ _ _ _) ?_
          rw [dist_comm (w.v439092 P sc.n a E), dist_comm (w.v439092 P sc.n a' w614549)]
          exact add_le_add d₂ d₃
      _ = 4 * sc.e + 4 * w176568 τ₀ sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.w487912 sc.w935568
  have w689903 : sc.e ≤ 1 := by linarith
  have w415612 : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]; nlinarith only [w689903, hG, he]
  have key := w.w560566 sc (J.approx _ hX') (J.approx X hX) (J'.mean Y' hY) (J'.approx Y' hY)
    (by linarith) (by linarith) (by linarith) (by linarith) w892596
  have h32 := w650363 hT
  have w018434 := w261272.w852755 hT
  have w706548 : 48 * sc.e ≤ 1000 * sc.T * sc.e := by nlinarith
  have w306891 : 16 / sc.T = (32 / sc.T) / 2 := by ring
  have w954907 : 4 * w176568 τ₀ sc.T ≤ 16 / sc.T := by
    have : 4 * (4 / sc.T) = 16 / sc.T := by ring
    linarith
  linarith

theorem w142024 {a b : ℕ → ℝ → ℝ≥0} (hab : ∀ m μ, a m μ ≤ b m μ) {Q Q' : ℕ} [NeZero Q]
    [NeZero Q'] (J : w.w514595 sc Q a) (J' : w.w514595 sc Q' b) (hQ : (Q' : ℝ) * sc.T ^ 4 ≤ Q) (hT : w841544 sc) :
    Le (w549808 Q Q') J.tow223076.tow889322 J'.tow223076.tow889322 (v670591 sc 1) := by
  refine ⟨fun d => (Equiv.addRight (((d.val : ℕ) : ZMod Q))).bijective, fun A X w611673 => ?_⟩
  have w800729 : (fun o => w549808 Q Q' (A o) (X o)) = v156606 A (w136914 X) := by
    funext o; simp [w549808, v156606, w136914]
  show dist (J.Y A ⊞₂ J'.Y X) (J.Y (fun o => w549808 Q Q' (A o) (X o)) ⊞₂ J'.Y X) ≤ v670591 sc 1
  rw [w800729, dist_comm]
  exact w765808 hT J J' hab w611673 hQ

end w920300.w648824.w423526
