import P.M35822

noncomputable section

open Set Metric

namespace w439130.w772194.v795747.v519249

open w864734

variable {N R : ℕ}

private theorem w420147 (x : Fin N → C(Icc (0 : ℝ) 1, ℂ)) (t : Icc (0 : ℝ) 1) :
    ‖(fun m => x m t : v506607 N)‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun m =>
    (ContinuousMap.norm_coe_le_norm (x m) t).trans (norm_le_pi_norm x m)

private theorem w971345 (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (r : ℝ) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ ∀ z ∈ closedBall (0 : v506607 N) r, ∀ z' ∈ closedBall (0 : v506607 N) r, ∀ i l,
      ‖MvPolynomial.eval z (F i l)‖ ≤ M ∧
        ‖MvPolynomial.eval z (F i l) - MvPolynomial.eval z' (F i l)‖ ≤ L * ‖z - z'‖ := by
  set Φ : v506607 N → Fin R → Fin N → ℂ := fun z i l => MvPolynomial.eval z (F i l) with hΦ
  have hd : ContDiff ℂ 1 Φ :=
    contDiff_pi.2 fun i => contDiff_pi.2 fun l => (AnalyticOnNhd.eval_mvPolynomial (F i l)).contDiff
  have hK : IsCompact (closedBall (0 : v506607 N) r) := isCompact_closedBall 0 r
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hd.continuous.continuousOn
  obtain ⟨L, hL⟩ := hd.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  refine ⟨max M 0, L, le_max_right _ _, L.2, fun z hz z' hz' i l => ⟨?_, ?_⟩⟩
  · calc ‖MvPolynomial.eval z (F i l)‖ = ‖Φ z i l‖ := rfl
      _ ≤ ‖Φ z‖ := (norm_le_pi_norm (Φ z i) l).trans (norm_le_pi_norm (Φ z) i)
      _ ≤ max M 0 := (hM z hz).trans (le_max_left _ _)
  · calc ‖MvPolynomial.eval z (F i l) - MvPolynomial.eval z' (F i l)‖ = ‖(Φ z - Φ z') i l‖ := rfl
      _ ≤ ‖Φ z - Φ z'‖ := (norm_le_pi_norm ((Φ z - Φ z') i) l).trans (norm_le_pi_norm (Φ z - Φ z') i)
      _ = dist (Φ z) (Φ z') := (dist_eq_norm _ _).symm
      _ ≤ L * dist z z' := hL.dist_le_mul z hz z' hz'
      _ = L * ‖z - z'‖ := by rw [dist_eq_norm]

private theorem w866312 (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : v506607 R)
    (x : Fin N → C(Icc (0 : ℝ) 1, ℂ)) (l : Fin N) (t : Icc (0 : ℝ) 1) :
    (∑ i, c i • MvPolynomial.aeval x (F i l)) t = v279246 F (fun m => x m t) c l := by
  simp [ContinuousMap.sum_apply, w679935, v279246]

private theorem w551713 (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : v506607 R) (z : v506607 N)
    (M : ℝ) (hM : ∀ i l, ‖MvPolynomial.eval z (F i l)‖ ≤ M) (l : Fin N) :
    ‖v279246 F z c l‖ ≤ R * ‖c‖ * M := by
  unfold v279246
  calc ‖∑ i, c i * MvPolynomial.eval z (F i l)‖ ≤ ∑ i : Fin R, ‖c‖ * M :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
          rw [norm_mul]
          exact mul_le_mul (norm_le_pi_norm c i) (hM i l) (norm_nonneg _) (norm_nonneg _))
    _ = R * ‖c‖ * M := by simp [mul_assoc]

private theorem w304910 (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : v506607 R) (z z' : v506607 N)
    (L : ℝ) (hL : ∀ i l, ‖MvPolynomial.eval z (F i l) - MvPolynomial.eval z' (F i l)‖ ≤ L * ‖z - z'‖)
    (l : Fin N) : ‖v279246 F z c l - v279246 F z' c l‖ ≤ R * ‖c‖ * L * ‖z - z'‖ := by
  unfold v279246
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ i, (c i * MvPolynomial.eval z (F i l) - c i * MvPolynomial.eval z' (F i l))‖
        ≤ ∑ i : Fin R, ‖c‖ * (L * ‖z - z'‖) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
          rw [← mul_sub, norm_mul]
          exact mul_le_mul (norm_le_pi_norm c i) (hL i l) (norm_nonneg _) (norm_nonneg _))
    _ = R * ‖c‖ * L * ‖z - z'‖ := by simp [mul_assoc]

private theorem w212673 (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (r M : ℝ)
    (hM : ∀ z ∈ closedBall (0 : v506607 N) r, ∀ i l, ‖MvPolynomial.eval z (F i l)‖ ≤ M) (w646646 : 0 ≤ M)
    (y : v506607 N) (c : v506607 R) (x : Fin N → C(Icc (0 : ℝ) 1, ℂ)) (hx : ‖x‖ ≤ r) :
    ‖w634882 F (y, c) x‖ ≤ ‖y‖ + R * ‖c‖ * M := by
  have h0 : 0 ≤ ‖y‖ + R * ‖c‖ * M := by positivity
  refine (pi_norm_le_iff_of_nonneg h0).2 fun l => ?_
  have h1 : ‖ContinuousMap.const (Icc (0 : ℝ) 1) (y l)‖ ≤ ‖y‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t => by simpa using norm_le_pi_norm y l
  have h2 : ‖∑ i, c i • MvPolynomial.aeval x (F i l)‖ ≤ R * ‖c‖ * M := by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
    rw [w866312]
    exact w551713 F c _ M (hM _ (mem_closedBall_zero_iff.2 ((w420147 x t).trans hx))) l
  calc ‖w634882 F (y, c) x l‖
        = ‖ContinuousMap.const (Icc (0 : ℝ) 1) (y l) + w151690 (∑ i, c i • MvPolynomial.aeval x (F i l))‖ := rfl
    _ ≤ ‖y‖ + R * ‖c‖ * M := (norm_add_le _ _).trans (add_le_add h1 ((w970136 _).trans h2))

private theorem w545324 (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (r L : ℝ) (w262360 : 0 ≤ L)
    (hL : ∀ z ∈ closedBall (0 : v506607 N) r, ∀ z' ∈ closedBall (0 : v506607 N) r, ∀ i l,
      ‖MvPolynomial.eval z (F i l) - MvPolynomial.eval z' (F i l)‖ ≤ L * ‖z - z'‖)
    (y : v506607 N) (c : v506607 R) (x x' : Fin N → C(Icc (0 : ℝ) 1, ℂ)) (hx : ‖x‖ ≤ r) (hx' : ‖x'‖ ≤ r) :
    ‖w634882 F (y, c) x - w634882 F (y, c) x'‖ ≤ R * ‖c‖ * L * ‖x - x'‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
  have he : (w634882 F (y, c) x - w634882 F (y, c) x') l =
      w151690 ((∑ i, c i • MvPolynomial.aeval x (F i l)) - ∑ i, c i • MvPolynomial.aeval x' (F i l)) := by
    simp only [Pi.sub_apply, w634882, map_sub]
    abel
  rw [he]
  refine (w970136 _).trans ((ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_)
  rw [ContinuousMap.sub_apply, w866312, w866312]
  refine (w304910 F c _ _ L
    (hL _ (mem_closedBall_zero_iff.2 ((w420147 x t).trans hx))
      _ (mem_closedBall_zero_iff.2 ((w420147 x' t).trans hx'))) l).trans ?_
  have : ‖(fun m => x m t : v506607 N) - fun m => x' m t‖ ≤ ‖x - x'‖ := by
    have w167635 : ((fun m => x m t : v506607 N) - fun m => x' m t) = fun m => (x - x') m t := by
      funext m; simp
    rw [w167635]; exact w420147 (x - x') t
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem w304965 (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (T : ℝ) (hT : 0 < T) :
    ∃ ρ > 0, ∃ X : v506607 N × v506607 R → (Fin N → C(Set.Icc (0 : ℝ) 1, ℂ)), ∀ (y : v506607 N) (c : v506607 R),
      ‖y‖ < T → ‖c‖ < ρ →
      w864734.w634882 F (y, c) (X (y, c)) = X (y, c) ∧ ‖X (y, c)‖ < T + 1 ∧
      (∀ x, ‖x‖ ≤ T + 1 → w864734.w634882 F (y, c) x = x → x = X (y, c)) ∧
      LipschitzOnWith (1 / 2) (w864734.w634882 F (y, c)) (Metric.ball 0 (T + 1)) := by
  obtain ⟨M, L, w646646, w262360, hML⟩ := w971345 F (T + 1)
  set ρ : ℝ := 1 / (2 * (R * (M + L) + 1)) with hρ
  have hD : 0 < R * (M + L) + 1 := by positivity
  have w401770 : 0 < ρ := by positivity
  have w740289 : ∀ c : v506607 R, ‖c‖ < ρ → R * ‖c‖ * M ≤ 1 / 2 ∧ R * ‖c‖ * L ≤ 1 / 2 := by
    intro c hc
    have hc' : (R * (M + L) + 1) * ‖c‖ ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hc.le hD.le
      rw [hρ] at this
      calc (R * (M + L) + 1) * ‖c‖ ≤ (R * (M + L) + 1) * (1 / (2 * (R * (M + L) + 1))) := this
        _ = 1 / 2 := by field_simp
    have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have hn := norm_nonneg c
    constructor <;> nlinarith [mul_nonneg hR w646646, mul_nonneg hR w262360, mul_nonneg (mul_nonneg hR w262360) hn,
      mul_nonneg (mul_nonneg hR w646646) hn]
  have key : ∀ p : v506607 N × v506607 R, ∃ x : Fin N → C(Icc (0 : ℝ) 1, ℂ), ‖p.1‖ < T → ‖p.2‖ < ρ →
      w634882 F p x = x ∧ ‖x‖ ≤ T + 1 := by
    rintro ⟨y, c⟩
    by_cases hp : ‖y‖ < T ∧ ‖c‖ < ρ
    · obtain ⟨hM', hL'⟩ := w740289 c hp.2
      set s : Set (Fin N → C(Icc (0 : ℝ) 1, ℂ)) := closedBall 0 (T + 1)
      have hmaps : MapsTo (w634882 F (y, c)) s s := fun x hx => by
        rw [mem_closedBall_zero_iff] at hx ⊢
        linarith [w212673 F (T + 1) M (fun z hz i l => (hML z hz z hz i l).1) w646646 y c x hx]
      have hcon : ContractingWith (1 / 2) (hmaps.restrict (w634882 F (y, c)) s s) := by
        refine ⟨NNReal.half_lt_self one_ne_zero, LipschitzWith.of_dist_le_mul ?_⟩
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
        rw [mem_closedBall_zero_iff] at ha hb
        have := w545324 F (T + 1) L w262360 (fun z hz z' hz' i l => (hML z hz z' hz' i l).2) y c a b ha hb
        simp only [MapsTo.val_restrict_apply, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
        calc ‖w634882 F (y, c) a - w634882 F (y, c) b‖ ≤ R * ‖c‖ * L * ‖a - b‖ := this
          _ ≤ 1 / 2 * ‖a - b‖ := mul_le_mul_of_nonneg_right hL' (norm_nonneg _)
      obtain ⟨x, hxs, hfix, -⟩ := hcon.exists_fixedPoint' (isClosed_closedBall.isComplete) hmaps
        (mem_closedBall_self (by linarith) : (0 : Fin N → C(Icc (0 : ℝ) 1, ℂ)) ∈ s) (edist_ne_top _ _)
      exact ⟨x, fun _ _ => ⟨hfix, mem_closedBall_zero_iff.1 hxs⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hp⟩
  choose X hX using key
  refine ⟨ρ, w401770, X, fun y c hy hc => ?_⟩
  obtain ⟨hfix, w755456⟩ := hX (y, c) hy hc
  obtain ⟨hM', hL'⟩ := w740289 c hc
  have hlip : ∀ a b : Fin N → C(Icc (0 : ℝ) 1, ℂ), ‖a‖ ≤ T + 1 → ‖b‖ ≤ T + 1 →
      ‖w634882 F (y, c) a - w634882 F (y, c) b‖ ≤ 1 / 2 * ‖a - b‖ := fun a b ha hb =>
    (w545324 F (T + 1) L w262360 (fun z hz z' hz' i l => (hML z hz z' hz' i l).2) y c a b ha hb).trans
      (mul_le_mul_of_nonneg_right hL' (norm_nonneg _))
  refine ⟨hfix, ?_, fun x hx w941451 => ?_, ?_⟩
  · rw [← hfix]
    linarith [w212673 F (T + 1) M (fun z hz i l => (hML z hz z hz i l).1) w646646 y c (X (y, c)) w755456]
  · have h := hlip x (X (y, c)) hx w755456
    rw [w941451, hfix] at h
    have : ‖x - X (y, c)‖ = 0 := by linarith [norm_nonneg (x - X (y, c))]
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  · refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    rw [dist_eq_norm, dist_eq_norm]
    rw [mem_ball_zero_iff] at ha hb
    simpa using hlip a b ha.le hb.le

end w439130.w772194.v795747.v519249
