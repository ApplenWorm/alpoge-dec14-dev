import P.M96740
import P.M09590
import P.M20512
import P.M38863
import P.M28288

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w439130.w705092.w823593

open w351395 w361294

variable {k d : ℕ}

private def w267389 (S : Frame k d) (u : w209440 k d) (a b h h' r : ℝ) (β : ℂ) (z : ℂ × ℂ)
    (q : Quot fun v w => (S.M u a b h' * (S.M u a b h)⁻¹) v = w) : Prop :=
  ∃ ε > 0, ball z.1 ε ⊆ ball β r \ {β} ∧ ∃ g : ℂ → ℂ, ContinuousOn g (ball z.1 ε) ∧ g z.1 = z.2 ∧
    (∀ T ∈ ball z.1 ε, (u.F T).IsRoot (g T)) ∧
    (∀ T ∈ ball z.1 ε, β.re < T.re → ∃ j, g T = S.Y j (u, T.re, T.im) ∧ Quot.mk _ j = q) ∧
    (∀ T ∈ ball z.1 ε, T.re < β.re →
      ∃ i, g T = S.Y i (u, T.re, T.im) ∧ Quot.mk _ (S.M u a b h i) = q)

private theorem w860699 (hP : w734492) (hC : w348369) (S : Frame k d)
    (u : w209440 k d) {a b h h' r : ℝ} {β : ℂ} (hk : 0 < k) (w795422 : β.re ∈ Ioo a b)
    (w588651 : β.im ∈ Ioo h h')
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → w799124 u x t) (hr : 0 < r)
    (w046396 : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') :
    Nat.card (ConnectedComponents (u.w482450 (ball β r \ {β}))) =
      Nat.card (Quot fun v w => (S.M u a b h' * (S.M u a b h)⁻¹) v = w) := by
  classical
  set E := u.w482450 (ball β r \ {β}) with hE
  set Q := Quot fun v w => (S.M u a b h' * (S.M u a b h)⁻¹) v = w with hQ
  have w459568 : ∀ z, z ∈ E ↔ z.1 ∈ ball β r \ {β} ∧ (u.F z.1).Separable ∧ (u.F z.1).IsRoot z.2 :=
    fun z => Iff.rfl
  have w581741 : ∀ T ∈ ball β r, T.re ∈ Icc a b := fun T hT => Ioo_subset_Icc_self (w046396 T hT).1
  have w706694 : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ t, w799124 u T.re t :=
    fun T hT w713276 t => hreg _ (w581741 T hT) t (Or.inl w713276)
  have hsep : ∀ T ∈ ball β r \ {β}, (u.F T).Separable := by
    rintro T ⟨hT, w874779⟩
    have w574403 : T.re ≠ β.re ∨ T.im ∈ Icc h h' \ {β.im} := by
      by_cases w048289 : T.re = β.re
      · exact Or.inr ⟨Ioo_subset_Icc_self (w046396 T hT).2, fun w863614 => w874779 (Complex.ext w048289 w863614)⟩
      · exact Or.inl w048289
    simpa [w799124] using hreg _ (w581741 T hT) T.im w574403
  have w074982 : ∀ T : ℂ, T.re ≠ β.re → T ∉ ({β} : Set ℂ) := fun T w713276 hT => w713276 (by rw [mem_singleton_iff.mp hT])
  have w432456 : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ j, (u.F T).IsRoot (S.Y j (u, T.re, T.im)) :=
    fun T hT w713276 j => by simpa using w595459 S u (w706694 T hT w713276) (t := T.im) j
  have w475601 : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ j, (T, S.Y j (u, T.re, T.im)) ∈ E :=
    fun T hT w713276 j => (w459568 _).2 ⟨⟨hT, w074982 T w713276⟩, hsep T ⟨hT, w074982 T w713276⟩, w432456 T hT w713276 j⟩
  have w980400 : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ y, (u.F T).IsRoot y →
      ∃ j, S.Y j (u, T.re, T.im) = y :=
    fun T hT w713276 y hy => w808788 S u (w706694 T hT w713276) (by simpa using hy)
  have hinj : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ j j',
      S.Y j (u, T.re, T.im) = S.Y j' (u, T.re, T.im) → j = j' :=
    fun T hT w713276 j j' w610183 => w007148 S u (w706694 T hT w713276) w610183
  have w704464 : ∀ (P : Set ℂ), P ⊆ ball β r → (∀ T ∈ P, T.re ≠ β.re) → ∀ j,
      ContinuousOn (fun T : ℂ => S.Y j (u, T.re, T.im)) P :=
    fun P hP' w713276 j T hT => (w164213 S u (w706694 T (hP' hT) (w713276 T hT)) j).continuousWithinAt
  have w153808 : ∀ T T' : ℂ, |T'.re - T.re| ≤ dist T' T := fun T T' => by
    rw [dist_eq_norm, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have hsq : ∀ (c : ℂ) (x t ε : ℝ), 0 < ε → |x - c.re| < ε → t = c.im → (⟨x, t⟩ : ℂ) ∈ ball c ε := by
    intro c x t ε hε hx ht
    apply w905760 hε.le
    simp only [ht, sub_self]
    nlinarith [abs_nonneg (x - c.re), sq_abs (x - c.re)]
  have w209862 : ∀ c : ℝ, Continuous (fun x : ℝ => (⟨x, c⟩ : ℂ)) := fun c => by
    have : (fun x : ℝ => (⟨x, c⟩ : ℂ)) = fun x : ℝ => (x : ℂ) + (c : ℂ) * Complex.I := by
      funext x; apply Complex.ext <;> simp
    rw [this]; fun_prop
  have w131962 : ∀ T ∈ ball β r, β.re < T.re →
      ∃ ε > 0, ball T ε ⊆ ball β r \ {β} ∧ ∀ T' ∈ ball T ε, β.re < T'.re := by
    intro T hT hlt
    refine ⟨min (T.re - β.re) (r - dist T β), lt_min (by linarith) (by linarith [mem_ball.mp hT]), ?_⟩
    have w048289 : ∀ T' ∈ ball T (min (T.re - β.re) (r - dist T β)), β.re < T'.re := by
      intro T' hT'
      have h1 := w153808 T T'
      have h2 := (mem_ball.mp hT').trans_le (min_le_left _ _)
      have := (abs_sub_lt_iff.mp (h1.trans_lt h2)).2
      linarith
    refine ⟨fun T' hT' => ⟨?_, w074982 T' (w048289 T' hT').ne'⟩, w048289⟩
    have h2 := (mem_ball.mp hT').trans_le (min_le_right _ _)
    exact mem_ball.mpr (by linarith [dist_triangle T' T β])
  have w101457 : ∀ T ∈ ball β r, T.re < β.re →
      ∃ ε > 0, ball T ε ⊆ ball β r \ {β} ∧ ∀ T' ∈ ball T ε, T'.re < β.re := by
    intro T hT hlt
    refine ⟨min (β.re - T.re) (r - dist T β), lt_min (by linarith) (by linarith [mem_ball.mp hT]), ?_⟩
    have w048289 : ∀ T' ∈ ball T (min (β.re - T.re) (r - dist T β)), T'.re < β.re := by
      intro T' hT'
      have h1 := w153808 T T'
      have h2 := (mem_ball.mp hT').trans_le (min_le_left _ _)
      have := (abs_sub_lt_iff.mp (h1.trans_lt h2)).1
      linarith
    refine ⟨fun T' hT' => ⟨?_, w074982 T' (w048289 T' hT').ne⟩, w048289⟩
    have h2 := (mem_ball.mp hT').trans_le (min_le_right _ _)
    exact mem_ball.mpr (by linarith [dist_triangle T' T β])
  have w233223 : ∀ T ∈ ball β r, β.re < T.re → ∀ j,
      w267389 S u a b h h' r β (T, S.Y j (u, T.re, T.im)) (Quot.mk _ j) := by
    intro T hT hlt j
    obtain ⟨ε, hε, hB, hR⟩ := w131962 T hT hlt
    refine ⟨ε, hε, hB, fun T' => S.Y j (u, T'.re, T'.im),
      w704464 _ (fun T' hT' => (hB hT').1) (fun T' hT' => (hR T' hT').ne') j, rfl,
      fun T' hT' => w432456 T' (hB hT').1 (hR T' hT').ne' j, fun T' _ _ => ⟨j, rfl, rfl⟩,
      fun T' hT' hlt' => absurd (hR T' hT') (not_lt.mpr hlt'.le)⟩
  have w961180 : ∀ T ∈ ball β r, T.re < β.re → ∀ i,
      w267389 S u a b h h' r β (T, S.Y i (u, T.re, T.im)) (Quot.mk _ (S.M u a b h i)) := by
    intro T hT hlt i
    obtain ⟨ε, hε, hB, hL⟩ := w101457 T hT hlt
    refine ⟨ε, hε, hB, fun T' => S.Y i (u, T'.re, T'.im),
      w704464 _ (fun T' hT' => (hB hT').1) (fun T' hT' => (hL T' hT').ne) i, rfl,
      fun T' hT' => w432456 T' (hB hT').1 (hL T' hT').ne i,
      fun T' hT' hlt' => absurd (hL T' hT') (not_lt.mpr hlt'.le), fun T' _ _ => ⟨i, rfl, rfl⟩⟩
  have hball : ∀ T ∈ ball β r \ {β}, ∃ ε > 0, ball T ε ⊆ ball β r \ {β} := fun T hT =>
    Metric.isOpen_iff.mp (isOpen_ball.sdiff isClosed_singleton) T hT
  have w400209 : ∀ z ∈ E, ∃ q, w267389 S u a b h h' r β z q := by
    intro z hz
    obtain ⟨⟨w552476, w986394⟩, hzs, hzr⟩ := (w459568 z).1 hz
    rcases lt_trichotomy z.1.re β.re with hl | heq | hg
    · obtain ⟨i, hi⟩ := w980400 z.1 w552476 hl.ne z.2 hzr
      have := w961180 z.1 w552476 hl i
      rw [hi] at this
      exact ⟨_, this⟩
    swap
    · obtain ⟨j, hj⟩ := w980400 z.1 w552476 hg.ne' z.2 hzr
      have := w233223 z.1 w552476 hg j
      rw [hj] at this
      exact ⟨_, this⟩
    obtain ⟨g, ε₀, hε₀, w783857, w101753, hgr, -⟩ := w728820 hP hk u hzs hzr
    obtain ⟨ε₁, hε₁, hB₁⟩ := hball z.1 ⟨w552476, w986394⟩
    set ε := min ε₀ ε₁ with w262948
    have hε : 0 < ε := lt_min hε₀ hε₁
    have w329860 : ball z.1 ε ⊆ ball β r \ {β} := (ball_subset_ball (min_le_right _ _)).trans hB₁
    have w220154 : ball z.1 ε ⊆ ball z.1 ε₀ := ball_subset_ball (min_le_left _ _)
    have w565417 : ContinuousOn g (ball z.1 ε) := w783857.mono w220154
    have w603327 : ∀ T ∈ ball z.1 ε, (u.F T).IsRoot (g T) := fun T hT => hgr T (w220154 hT)
    have w778906 : ∀ T ∈ ball z.1 ε, (u.F T).Separable := fun T hT => hsep T (w329860 hT)
    set w975152 : ℂ := ⟨z.1.re + ε / 2, z.1.im⟩ with hTR
    set w177507 : ℂ := ⟨z.1.re - ε / 2, z.1.im⟩ with w762939
    have w287828 : w975152 ∈ ball z.1 ε := hsq _ _ _ _ hε (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith) rfl
    have w747301 : w177507 ∈ ball z.1 ε := hsq _ _ _ _ hε
      (by rw [show z.1.re - ε / 2 - z.1.re = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith) rfl
    have w486561 : β.re < w975152.re := by simp only [hTR]; linarith
    have w890959 : w177507.re < β.re := by simp only [w762939]; linarith
    set w929580 := ball z.1 ε ∩ {T : ℂ | β.re < T.re}
    set w949582 := ball z.1 ε ∩ {T : ℂ | T.re < β.re}
    have w108666 : IsPreconnected w929580 := ((convex_ball _ _).inter (convex_halfSpace_re_gt β.re)).isPreconnected
    have w971877 : IsPreconnected w949582 := ((convex_ball _ _).inter (convex_halfSpace_re_lt β.re)).isPreconnected
    obtain ⟨j, hj⟩ := w980400 w975152 (w329860 w287828).1 w486561.ne' (g w975152) (w603327 w975152 w287828)
    obtain ⟨i, hi⟩ := w980400 w177507 (w329860 w747301).1 w890959.ne (g w177507) (w603327 w177507 w747301)
    have w574969 : EqOn g (fun T : ℂ => S.Y j (u, T.re, T.im)) w929580 :=
      w777113 hP hk u w108666 (fun T hT => w778906 T hT.1) (w565417.mono inter_subset_left)
        (w704464 _ (fun T hT => (w329860 hT.1).1) (fun T hT => hT.2.ne') j) (fun T hT => w603327 T hT.1)
        (fun T hT => w432456 T (w329860 hT.1).1 hT.2.ne' j) ⟨w287828, w486561⟩ hj.symm
    have w549564 : EqOn g (fun T : ℂ => S.Y i (u, T.re, T.im)) w949582 :=
      w777113 hP hk u w971877 (fun T hT => w778906 T hT.1) (w565417.mono inter_subset_left)
        (w704464 _ (fun T hT => (w329860 hT.1).1) (fun T hT => hT.2.ne) i) (fun T hT => w603327 T hT.1)
        (fun T hT => w432456 T (w329860 hT.1).1 hT.2.ne i) ⟨w747301, w890959⟩ hi.symm
    have w694230 : z.1.im ≠ β.im := fun h' => w986394 (mem_singleton_iff.mpr (Complex.ext heq h'))
    have w340144 : ∀ (η : ℝ → ℂ), ContinuousOn η (Icc w177507.re w975152.re) →
        (∀ x ∈ Icc w177507.re w975152.re, (u.F ⟨x, z.1.im⟩).IsRoot (η x)) → η w177507.re = g w177507 → η w975152.re = g w975152 := by
      intro η w528013 w516342 hη₁
      set w357067 := (fun x : ℝ => (⟨x, z.1.im⟩ : ℂ)) '' Icc w177507.re w975152.re
      have hHs : w357067 ⊆ ball z.1 ε := by
        rintro _ ⟨x, hx, rfl⟩
        refine hsq _ _ _ _ hε (abs_sub_lt_iff.mpr ⟨?_, ?_⟩) rfl
        · have := hx.2; simp only [hTR] at this; linarith
        · have := hx.1; simp only [w762939] at this; linarith
      have w069535 : IsPreconnected w357067 := isPreconnected_Icc.image _ (w209862 _).continuousOn
      have w214820 := w777113 hP hk u w069535 (fun T hT => w778906 T (hHs hT))
        (w565417.mono hHs) (g₂ := fun T => η T.re)
        (w528013.comp Complex.continuous_re.continuousOn (by rintro _ ⟨x, hx, rfl⟩; exact hx))
        (fun T hT => w603327 T (hHs hT)) (by rintro _ ⟨x, hx, rfl⟩; exact w516342 x hx)
        (T₀ := w177507) ⟨w177507.re, left_mem_Icc.mpr (by simp only [w762939, hTR]; linarith), rfl⟩ hη₁.symm
      exact (w214820 ⟨w975152.re, right_mem_Icc.mpr (by simp only [w762939, hTR]; linarith), rfl⟩).symm
    have w745805 := (w329860 w287828).1
    have w760966 := (w329860 w747301).1
    have hq : (Quot.mk _ j : Q) = Quot.mk _ (S.M u a b h i) := by
      rcases lt_or_gt_of_ne w694230 with hlo | hhi
      · obtain ⟨w223311, hM⟩ := w794933 hC S u hk w795422 w588651 hreg (x₁ := w177507.re) (x₂ := w975152.re)
          (t := z.1.im) (w046396 w177507 w760966).1.1.le w890959 w486561 (w046396 w975152 w745805).1.2.le
          (w046396 z.1 w552476).2.1.le hlo
        obtain ⟨η, w528013, w516342, hη₁, hη₂⟩ := S.cross u w177507.re w975152.re z.1.im i w223311
        have e1 : η w975152.re = g w975152 := w340144 η w528013 w516342 (by rw [hη₁]; exact (w549564 ⟨w747301, w890959⟩).symm)
        have e2 : S.Y j (u, w975152.re, w975152.im) = S.Y (S.M u w177507.re w975152.re z.1.im i) (u, w975152.re, w975152.im) :=
          (w574969 ⟨w287828, w486561⟩).symm.trans (e1.symm.trans hη₂)
        rw [hinj w975152 w745805 w486561.ne' _ _ e2, hM]
      · obtain ⟨w223311, hM⟩ := w760378 hC S u hk w795422 w588651 hreg (x₁ := w177507.re) (x₂ := w975152.re)
          (t := z.1.im) (w046396 w177507 w760966).1.1.le w890959 w486561 (w046396 w975152 w745805).1.2.le
          hhi (w046396 z.1 w552476).2.2.le
        obtain ⟨η, w528013, w516342, hη₁, hη₂⟩ := S.cross u w177507.re w975152.re z.1.im i w223311
        have e1 : η w975152.re = g w975152 := w340144 η w528013 w516342 (by rw [hη₁]; exact (w549564 ⟨w747301, w890959⟩).symm)
        have e2 : S.Y j (u, w975152.re, w975152.im) = S.Y (S.M u w177507.re w975152.re z.1.im i) (u, w975152.re, w975152.im) :=
          (w574969 ⟨w287828, w486561⟩).symm.trans (e1.symm.trans hη₂)
        rw [hinj w975152 w745805 w486561.ne' _ _ e2, hM]
        exact (Quot.sound (by simp)).symm
    refine ⟨Quot.mk _ j, ε, hε, w329860, g, w565417, w101753, w603327, fun T hT hlt => ⟨j, w574969 ⟨hT, hlt⟩, rfl⟩,
      fun T hT hlt => ⟨i, w549564 ⟨hT, hlt⟩, hq.symm⟩⟩
  have w238992 : ∀ z ∈ E, ∀ q₁ q₂, w267389 S u a b h h' r β z q₁ → w267389 S u a b h h' r β z q₂ →
      q₁ = q₂ := by
    intro z hz q₁ q₂ ⟨ε₁, hε₁, hB₁, g₁, hc₁, hz₁, hr₁, hR₁, hL₁⟩ ⟨ε₂, hε₂, hB₂, g₂, hc₂, hz₂, hr₂, hR₂, hL₂⟩
    set ε := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    have hs₁ : ball z.1 ε ⊆ ball z.1 ε₁ := ball_subset_ball (min_le_left _ _)
    have hs₂ : ball z.1 ε ⊆ ball z.1 ε₂ := ball_subset_ball (min_le_right _ _)
    have w214820 : EqOn g₁ g₂ (ball z.1 ε) :=
      w777113 hP hk u (convex_ball _ _).isPreconnected
        (fun T hT => hsep T (hB₁ (hs₁ hT))) (hc₁.mono hs₁) (hc₂.mono hs₂) (fun T hT => hr₁ T (hs₁ hT))
        (fun T hT => hr₂ T (hs₂ hT)) (mem_ball_self hε) (hz₁.trans hz₂.symm)
    by_cases w019762 : β.re ≤ z.1.re
    · set T : ℂ := ⟨z.1.re + ε / 2, z.1.im⟩
      have hT : T ∈ ball z.1 ε :=
        hsq _ _ _ _ hε (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith) rfl
      have w451323 : β.re < T.re := by show β.re < z.1.re + ε / 2; linarith
      obtain ⟨j₁, e₁, rfl⟩ := hR₁ T (hs₁ hT) w451323
      obtain ⟨j₂, e₂, rfl⟩ := hR₂ T (hs₂ hT) w451323
      rw [hinj T (hB₁ (hs₁ hT)).1 w451323.ne' j₁ j₂ (e₁.symm.trans ((w214820 hT).trans e₂))]
    · rw [not_le] at w019762
      set T : ℂ := ⟨z.1.re - ε / 2, z.1.im⟩
      have hT : T ∈ ball z.1 ε := hsq _ _ _ _ hε
        (by rw [show z.1.re - ε / 2 - z.1.re = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
            linarith) rfl
      have w451323 : T.re < β.re := by show z.1.re - ε / 2 < β.re; linarith
      obtain ⟨i₁, e₁, rfl⟩ := hL₁ T (hs₁ hT) w451323
      obtain ⟨i₂, e₂, rfl⟩ := hL₂ T (hs₂ hT) w451323
      rw [hinj T (hB₁ (hs₁ hT)).1 w451323.ne i₁ i₂ (e₁.symm.trans ((w214820 hT).trans e₂))]
  have w303042 : ∀ z ∈ E, ∀ q, w267389 S u a b h h' r β z q →
      ∀ᶠ z' in 𝓝 z, z' ∈ E → w267389 S u a b h h' r β z' q := by
    intro z hz q ⟨ε, hε, hB, g, hc, w101753, hr', hR, hL⟩
    obtain ⟨-, hzs, hzr⟩ := (w459568 z).1 hz
    obtain ⟨g₀, ε₀, hε₀, hc₀, hz₀, hr₀, w407711⟩ := w728820 hP hk u hzs hzr
    set δ := min ε ε₀
    have hδ : 0 < δ := lt_min hε hε₀
    have hs : ball z.1 δ ⊆ ball z.1 ε := ball_subset_ball (min_le_left _ _)
    have hs₀ : ball z.1 δ ⊆ ball z.1 ε₀ := ball_subset_ball (min_le_right _ _)
    have w214820 : EqOn g g₀ (ball z.1 δ) :=
      w777113 hP hk u (convex_ball _ _).isPreconnected
        (fun T hT => hsep T (hB (hs hT))) (hc.mono hs) (hc₀.mono hs₀) (fun T hT => hr' T (hs hT))
        (fun T hT => hr₀ T (hs₀ hT)) (mem_ball_self hδ) (w101753.trans hz₀.symm)
    have h1 : ∀ᶠ z' in 𝓝 z, z'.1 ∈ ball z.1 δ :=
      (continuous_fst.tendsto z).eventually (ball_mem_nhds z.1 hδ)
    filter_upwards [h1, w407711] with z' w909361 w779085 w278409
    have w482319 : z'.2 = g z'.1 := (w779085 ((w459568 z').1 w278409).2.2).trans (w214820 w909361).symm
    have hd : dist z'.1 z.1 < ε := (mem_ball.mp w909361).trans_le (min_le_left _ _)
    have hsub : ball z'.1 (ε - dist z'.1 z.1) ⊆ ball z.1 ε := ball_subset_ball' (by linarith)
    exact ⟨ε - dist z'.1 z.1, by linarith, hsub.trans hB, g, hc.mono hsub, w482319.symm,
      fun T hT => hr' T (hsub hT), fun T hT => hR T (hsub hT), fun T hT => hL T (hsub hT)⟩
  have : Nonempty Q := ⟨Quot.mk _ ⟨0, hk⟩⟩
  let c : ℂ × ℂ → Q := fun z => Classical.epsilon (w267389 S u a b h h' r β z)
  have w540364 : ∀ z ∈ E, w267389 S u a b h h' r β z (c z) := fun z hz =>
    Classical.epsilon_spec (w400209 z hz)
  have w623760 : ∀ z ∈ E, ∀ q, w267389 S u a b h h' r β z q → c z = q := fun z hz q hq =>
    w238992 z hz _ _ (w540364 z hz) hq
  have hloc : ∀ z ∈ E, ∀ᶠ z' in 𝓝[E] z, c z' = c z := by
    intro z hz
    filter_upwards [nhdsWithin_le_nhds (w303042 z hz _ (w540364 z hz)), self_mem_nhdsWithin]
      with w hw w105981
    exact w623760 w w105981 _ (hw w105981)
  set p : ℂ := ⟨β.re + r / 2, β.im⟩ with hp
  have w386718 : p ∈ ball β r := hsq _ _ _ _ hr (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith) rfl
  have hpre : β.re < p.re := by show β.re < β.re + r / 2; linarith
  let base : Fin k → ℂ × ℂ := fun j => (p, S.Y j (u, p.re, p.im))
  have hbase : ∀ j, base j ∈ E := fun j => w475601 p w386718 hpre.ne' j
  have w385269 : ∀ j, c (base j) = Quot.mk _ j := fun j => w623760 _ (hbase j) _ (w233223 p w386718 hpre j)
  have w424931 : ∀ i j, (S.M u a b h' * (S.M u a b h)⁻¹) i = j →
      base j ∈ connectedComponentIn E (base i) := fun i j hij =>
    w459383.w726311 hC S u hk w795422 w588651 hreg w046396 hpre w386718 ⟨1, by simpa using hij⟩
  have w208364 : ∀ {x y w : ℂ × ℂ}, y ∈ connectedComponentIn E x → w ∈ connectedComponentIn E y →
      w ∈ connectedComponentIn E x := fun h1 h2 => by rwa [connectedComponentIn_eq h1]
  have w063823 : ∀ T ∈ ball β r, β.re < T.re → ∀ j,
      base j ∈ connectedComponentIn E (T, S.Y j (u, T.re, T.im)) := by
    intro T hT hlt j
    have w069535 : IsPreconnected (ball β r ∩ {T : ℂ | β.re < T.re}) :=
      ((convex_ball _ _).inter (convex_halfSpace_re_gt β.re)).isPreconnected
    exact w173207 w069535
      (w704464 _ (fun T hT => hT.1) (fun T hT => hT.2.ne') j)
      (fun T hT => w475601 T hT.1 hT.2.ne' j) ⟨hT, hlt⟩ ⟨w386718, hpre⟩
  have w460000 : ∀ T ∈ ball β r, T.re < β.re → ∀ i,
      base (S.M u a b h i) ∈ connectedComponentIn E (T, S.Y i (u, T.re, T.im)) := by
    intro T hT hlt i
    set w066048 : ℂ := ⟨β.re - r / 2, β.im - r / 2⟩ with hpL
    set w391192 : ℂ := ⟨β.re + r / 2, β.im - r / 2⟩ with w718960
    have w367731 : (r / 2) ^ 2 + (r / 2) ^ 2 < r ^ 2 := by nlinarith
    have w346100 : w066048 ∈ ball β r := w905760 hr.le (by simp only [hpL]; ring_nf; ring_nf at w367731; linarith)
    have w211436 : w391192 ∈ ball β r := w905760 hr.le (by simp only [w718960]; ring_nf; ring_nf at w367731; linarith)
    have w331759 : w066048.re < β.re := by show β.re - r / 2 < β.re; linarith
    have w363975 : β.re < w391192.re := by show β.re < β.re + r / 2; linarith
    have h1 : (w066048, S.Y i (u, w066048.re, w066048.im)) ∈ connectedComponentIn E (T, S.Y i (u, T.re, T.im)) := by
      have w069535 : IsPreconnected (ball β r ∩ {T : ℂ | T.re < β.re}) :=
        ((convex_ball _ _).inter (convex_halfSpace_re_lt β.re)).isPreconnected
      exact w173207 w069535
        (w704464 _ (fun T hT => hT.1) (fun T hT => hT.2.ne) i)
        (fun T hT => w475601 T hT.1 hT.2.ne i) ⟨hT, hlt⟩ ⟨w346100, w331759⟩
    obtain ⟨w223311, hM⟩ := w794933 hC S u hk w795422 w588651 hreg (x₁ := w066048.re) (x₂ := w391192.re)
      (t := β.im - r / 2) (w046396 w066048 w346100).1.1.le w331759 w363975 (w046396 w391192 w211436).1.2.le
      (w046396 w066048 w346100).2.1.le (by linarith)
    obtain ⟨η, w528013, w516342, hη₁, hη₂⟩ := S.cross u w066048.re w391192.re (β.im - r / 2) i w223311
    set w357067 := (fun x : ℝ => (⟨x, β.im - r / 2⟩ : ℂ)) '' Icc w066048.re w391192.re
    have hHs : ∀ T ∈ w357067, T ∈ ball β r \ {β} := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨w905760 hr.le ?_, fun w332909 => ?_⟩
      · have hx1 := hx.1; have hx2 := hx.2
        simp only [hpL, w718960] at hx1 hx2
        have : (x - β.re) ^ 2 ≤ (r / 2) ^ 2 := by nlinarith
        show (x - β.re) ^ 2 + (β.im - r / 2 - β.im) ^ 2 < r ^ 2
        nlinarith
      · have := congrArg Complex.im (mem_singleton_iff.mp w332909)
        simp at this; linarith
    have h2 : (w391192, η w391192.re) ∈ connectedComponentIn E (w066048, η w066048.re) :=
      w173207 (f := fun T => η T.re)
        (isPreconnected_Icc.image _ (w209862 _).continuousOn)
        (w528013.comp Complex.continuous_re.continuousOn (by rintro _ ⟨x, hx, rfl⟩; exact hx))
        (by rintro _ ⟨x, hx, rfl⟩; exact (w459568 _).2 ⟨hHs _ ⟨x, hx, rfl⟩, hsep _ (hHs _ ⟨x, hx, rfl⟩), w516342 x hx⟩)
        ⟨w066048.re, left_mem_Icc.mpr (by linarith), rfl⟩ ⟨w391192.re, right_mem_Icc.mpr (by linarith), rfl⟩
    rw [hη₁, hη₂, hM] at h2
    exact w208364 h1 (w208364 h2 (w063823 w391192 w211436 w363975 _))
  have hcover : ∀ z ∈ E, ∃ j, base j ∈ connectedComponentIn E z := by
    intro z hz
    obtain ⟨q, ε, hε, hB, g, w783857, w101753, hgr, hR, hL⟩ := w400209 z hz
    have w051258 : ∀ T ∈ ball z.1 ε, (T, g T) ∈ connectedComponentIn E z := by
      intro T hT
      have := w173207 (convex_ball z.1 ε).isPreconnected w783857
        (fun T hT => (w459568 _).2 ⟨hB hT, hsep T (hB hT), hgr T hT⟩) (mem_ball_self hε) hT
      rwa [w101753] at this
    by_cases w019762 : β.re ≤ z.1.re
    · set T : ℂ := ⟨z.1.re + ε / 2, z.1.im⟩
      have hT : T ∈ ball z.1 ε :=
        hsq _ _ _ _ hε (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith) rfl
      have w451323 : β.re < T.re := by show β.re < z.1.re + ε / 2; linarith
      obtain ⟨j, hj, -⟩ := hR T hT w451323
      have := w051258 T hT
      rw [hj] at this
      exact ⟨j, w208364 this (w063823 T (hB hT).1 w451323 j)⟩
    · rw [not_le] at w019762
      set T : ℂ := ⟨z.1.re - ε / 2, z.1.im⟩
      have hT : T ∈ ball z.1 ε := hsq _ _ _ _ hε
        (by rw [show z.1.re - ε / 2 - z.1.re = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
            linarith) rfl
      have w451323 : T.re < β.re := by show z.1.re - ε / 2 < β.re; linarith
      obtain ⟨i, hi, -⟩ := hL T hT w451323
      have := w051258 T hT
      rw [hi] at this
      exact ⟨_, w208364 this (w460000 T (hB hT).1 w451323 i)⟩
  exact w436717.w401668 c hloc base hbase w385269 w424931 hcover

private theorem v509915 {a b h h' : ℝ} {β : ℂ} (w795422 : β.re ∈ Ioo a b)
    (w588651 : β.im ∈ Ioo h h') :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h' := by
  have h₀ : 0 < min (min (β.re - a) (b - β.re)) (min (β.im - h) (h' - β.im)) := by
    simp only [lt_min_iff, sub_pos]; exact ⟨⟨w795422.1, w795422.2⟩, w588651.1, w588651.2⟩
  filter_upwards [Ioo_mem_nhdsGT h₀] with r ⟨hr, hr₀⟩
  refine ⟨hr, fun T hT => ?_⟩
  have hd : dist T β < r := mem_ball.mp hT
  have h1 : |T.re - β.re| ≤ dist T β := by
    rw [dist_eq_norm, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have h2 : |T.im - β.im| ≤ dist T β := by
    rw [dist_eq_norm, ← Complex.sub_im]; exact Complex.abs_im_le_norm _
  have hm := lt_min_iff.mp hr₀
  have hm1 := lt_min_iff.mp hm.1
  have w304552 := lt_min_iff.mp hm.2
  obtain ⟨w984677, h1b⟩ := abs_sub_lt_iff.mp (h1.trans_lt hd)
  obtain ⟨w536068, h2b⟩ := abs_sub_lt_iff.mp (h2.trans_lt hd)
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem w752309 : w836085 := by
  intro hP hC k d S u a b h h' β hk w795422 w588651 hreg
  refine ⟨?_, ?_⟩
  · filter_upwards [v509915 w795422 w588651] with r ⟨hr, w046396⟩
    exact w860699 hP hC S u hk w795422 w588651 hreg hr w046396
  · filter_upwards [v509915 w795422 w588651] with r ⟨hr, w046396⟩
    intro x t j j' hT hx hj
    split_ifs at hj with hlt
    · exact w459383.w386442 hC S u hk w795422 w588651 hreg w046396 hlt hT hj
    · exact w459383.w726311 hC S u hk w795422 w588651 hreg w046396
        (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hx)) hT hj

end w439130.w705092.w823593
