module

public import P.M48366
public import P.M64267
public import P.M10499

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w233765

open w883580 w357961 w357961.w080701 w903466 w920300.w648824

variable {w : w883580.w178017} {sc : w816080} {a b : ℕ → ℝ → ℝ≥0}

theorem w966141 (hT : w841544 sc) : 1000 / sc.T ≤ v670591 sc 1 := by
  have w911673 : (10 : ℝ) ^ 6 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have w735590 : 0 < sc.T := lt_of_lt_of_le (by positivity) w911673
  obtain ⟨u, hu⟩ : ∃ u, u = sc.T ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ Real.rpow_pos_of_pos w735590 _
  have w000959 : sc.T = u ^ 3 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul w735590.le]; norm_num
  have w032394 : v670591 sc 1 = u⁻¹ := by
    unfold v670591; rw [pow_one, Real.rpow_neg w735590.le, ← hu]
  have w850548 : 100 ≤ u := by
    by_contra h
    rw [not_le] at h
    have hlt : u ^ 3 < 100 ^ 3 := pow_lt_pow_left₀ h hu0.le (by norm_num)
    rw [w000959] at w911673
    norm_num at hlt w911673
    linarith
  rw [w032394, w000959, div_le_iff₀ (by positivity)]
  have h3 : u⁻¹ * u ^ 3 = u ^ 2 := by field_simp
  rw [h3]
  nlinarith

theorem w146912 (hT : w841544 sc) {τ₀ : ℝ} (w647906 : 0 ≤ τ₀) (w315988 : τ₀ ≤ 2 * (sc.T ^ 4)⁻¹) :
    w176568 τ₀ sc.T ≤ 4 / sc.T := by
  have w850987 : (10 : ℝ) ^ 3 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have w216720 : (0 : ℝ) < sc.T ^ 4 := by positivity
  have hx : (0 : ℝ) < 2 / sc.T := by positivity
  have hx1 : 2 / sc.T ≤ 1 / 100 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have w501123 : (2 / sc.T) ^ 4 = 16 * (sc.T ^ 4)⁻¹ := by rw [div_pow, div_eq_mul_inv]; norm_num
  have w114572 : 0 ≤ (sc.T ^ 4)⁻¹ := inv_nonneg.2 w216720.le
  have h4 : τ₀ * sc.T ^ 4 ≤ 2 := by
    have := mul_le_mul_of_nonneg_right w315988 w216720.le
    rwa [mul_assoc, inv_mul_cancel₀ w216720.ne', mul_one] at this
  have hL : τ₀ * sc.T ≤ (2 / sc.T) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    have h5 : τ₀ * sc.T ^ 3 ≤ τ₀ * sc.T ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) w647906
    have e1 : τ₀ * sc.T * sc.T ^ 2 = τ₀ * sc.T ^ 3 := by ring
    rw [e1]; linarith
  have hb := w423526.w637710 w647906 hx hx1 (by rw [w501123]; linarith) hL
  unfold w176568
  rw [show 4 / sc.T = √((2 * (2 / sc.T)) ^ 2) by rw [Real.sqrt_sq (by positivity)]; ring]
  exact Real.sqrt_le_sqrt hb

theorem w581311 (hT : w841544 sc) {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : ℕ → ℝ → ℝ≥0}
    (J : w.w514595 sc q a) (J' : w.w514595 sc q' a') (ha : ∀ m μ, a m μ ≤ a' m μ) {X : w131897 → ZMod q}
    {Y' : w131897 → ZMod q'} (hXY : w369767 (v908891 X Y')) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) :
    dist (J.Y (v156606 X (w136914 Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤ 24 * sc.e + 16 / sc.T := by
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
    have hb := w423526.w637710 w647906 hx hx1 (by rw [w501123]; linarith) hL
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
  have w954907 : 4 * w176568 τ₀ sc.T ≤ 16 / sc.T := by
    have : 4 * (4 / sc.T) = 16 / sc.T := by ring
    linarith
  linarith


theorem w745615 {q Q : ℕ} [NeZero q] [NeZero Q] (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) :
    (q : ℝ) / Q ≤ 1 / 4 ∧ 0 ≤ 2 * ((q : ℝ) / Q) + 2 * sc.τ ∧
      2 * ((q : ℝ) / Q) + 2 * sc.τ ≤ 2 * (sc.T ^ 4)⁻¹ := by
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w190203 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have w307765 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have w216720 : (0 : ℝ) < sc.T ^ 4 := by positivity
  have w240912 : (0 : ℝ) < sc.T ^ 6 := by positivity
  have w957931 : (0 : ℝ) < sc.T ^ 10 := by positivity
  have w502249 : (q : ℝ) / Q ≤ (sc.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ w307765, inv_mul_eq_div, le_div_iff₀ w957931]; exact hQ
  have w911673 : (4 : ℝ) ≤ sc.T ^ 6 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) w879478 6)
  have h4 : (1 : ℝ) ≤ sc.T ^ 4 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) w879478 4)
  have hsplit : (sc.T ^ 10)⁻¹ = (sc.T ^ 4)⁻¹ * (sc.T ^ 6)⁻¹ := by
    rw [← mul_inv, ← pow_add]
  have w422271 : (sc.T ^ 6)⁻¹ ≤ 1 / 4 := by
    rw [one_div]; exact (inv_le_inv₀ w240912 (by norm_num)).2 w911673
  have w506359 : (sc.T ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h4
  have w176900 : 0 ≤ (sc.T ^ 4)⁻¹ := inv_nonneg.2 w216720.le
  have w728137 : (sc.T ^ 4)⁻¹ * (sc.T ^ 6)⁻¹ ≤ (sc.T ^ 4)⁻¹ * (1 / 4) :=
    mul_le_mul_of_nonneg_left w422271 w176900
  have w551961 : 0 < sc.τ := sc.w282656
  have he0 : 0 < sc.e := sc.w126749
  have he1 : sc.e ≤ 1 / 100 := sc.w424259
  have hτ : sc.τ ≤ sc.e ^ 4 / sc.T ^ 4 := by rw [← div_pow]; exact sc.w840497
  have w908112 : sc.e ^ 4 ≤ 1 / 4 := by
    have : sc.e ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ he0.le he1 4
    linarith [show ((1 : ℝ) / 100) ^ 4 ≤ 1 / 4 by norm_num]
  have hτ' : sc.τ ≤ (sc.T ^ 4)⁻¹ * (1 / 4) := by
    calc sc.τ ≤ sc.e ^ 4 / sc.T ^ 4 := hτ
      _ = sc.e ^ 4 * (sc.T ^ 4)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (1 / 4) * (sc.T ^ 4)⁻¹ := mul_le_mul_of_nonneg_right w908112 w176900
      _ = (sc.T ^ 4)⁻¹ * (1 / 4) := mul_comm _ _
  have hr0 : 0 ≤ (q : ℝ) / Q := by positivity
  refine ⟨by linarith, by linarith, by linarith⟩

theorem w839499 {Γ Δ : Type} {L : w131897 → Γ} {L' : w131897 → Δ} (w734074 : Indep L L')
    {x y y' : w.A.M.F} (hx : x.v463997 = 0) (hxL : v050344 L x) (hy : v050344 L' y) (hy' : v050344 L' y') :
    (x ⊞₂ y) ⊞₂ y' = x ⊞₂ (y ⊞₂ y') := by
  have i0 : w521195 (0 : w.A.M.F) := w518011 (by rw [w560912.w745794])
  have w526108 : w521195 (x ⊞₂ 0) := by rw [w360789]; exact w518011 hx
  have h := (w986775 (W := w.A.tow058570) w734074 (w518011 hx) i0 w526108 hxL (v887503.w918122 L) hy hy').2.2
  simpa only [w305512, w360789] using h

theorem w458634 {Γ Δ : Type} {L : w131897 → Γ} {L' : w131897 → Δ} (w734074 : Indep L L')
    {x x' y : w.A.M.F} (hx : x.v463997 = 0) (hx' : x'.v463997 = 0) (hxL : v050344 L x) (w181719 : v050344 L x') (hy : v050344 L' y) :
    (x ⊞₂ y) ⊞₂ x' = (x ⊞₂ x') ⊞₂ y := by
  have w124384 : w521195 (x ⊞₂ x') := w518011 (by rw [w560912.w115079, hx, hx']; ring)
  have h := (w986775 (W := w.A.tow058570) w734074 (w518011 hx) (w518011 hx') w124384 hxL w181719 hy
    (v887503.w918122 L')).2.2
  simpa only [w360789] using h

theorem w128941 {Γ Δ : Type} {L : w131897 → Γ} {L' : w131897 → Δ} (w734074 : Indep L L')
    {x x' y : w.A.M.F} (hx : x.v463997 = 0) (hx' : x'.v463997 = 0) (hxL : v050344 L x) (w181719 : v050344 L x') (hy : v050344 L' y) :
    dist (x ⊞₂ y) (x' ⊞₂ y) = dist x x' := by
  have w124384 : w521195 (x ⊞₂ x') := w518011 (by rw [w560912.w115079, hx, hx']; ring)
  have h := (w986775 (W := w.A.tow058570) w734074 (w518011 hx) (w518011 hx') w124384 hxL w181719 hy hy).1
  rw [dist_self] at h
  have h2 : dist (x ⊞₂ y) (x' ⊞₂ y) ^ 2 = dist x x' ^ 2 := by rw [h]; ring
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h2

end w920300.w233765
