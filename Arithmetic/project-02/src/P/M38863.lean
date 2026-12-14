import P.M20512

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w439130.w705092.w823593.w459383

open w351395

variable {k d : ℕ}

private theorem w064186 {α : Type*} (f : Equiv.Perm α) (x : α) : f (f⁻¹ x) = x := by simp

private theorem w105037 (τ : ℝ) : Continuous fun y : ℝ => (⟨y, τ⟩ : ℂ) := by
  have : (fun y : ℝ => (⟨y, τ⟩ : ℂ)) = fun y : ℝ => ((y : ℝ) : ℂ) + ((τ : ℝ) : ℂ) * Complex.I := by
    funext y; apply Complex.ext <;> simp
  rw [this]
  exact Complex.continuous_ofReal.add continuous_const

private theorem w407389 (y : ℝ) : Continuous fun τ : ℝ => (⟨y, τ⟩ : ℂ) := by
  have : (fun τ : ℝ => (⟨y, τ⟩ : ℂ)) = fun τ : ℝ => ((y : ℝ) : ℂ) + ((τ : ℝ) : ℂ) * Complex.I := by
    funext τ; apply Complex.ext <;> simp
  rw [this]
  exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

private theorem w283633 {β : ℂ} {r ε s y τ : ℝ} (hr : 0 ≤ r) (w335074 : ε ^ 2 + s ^ 2 < r ^ 2)
    (hy : |y - β.re| ≤ ε) (hτ : |τ - β.im| ≤ s) : (⟨y, τ⟩ : ℂ) ∈ ball β r := by
  apply w905760 hr
  have h1 : (y - β.re) ^ 2 ≤ ε ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have h2 : (τ - β.im) ^ 2 ≤ s ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hτ 2
  show (y - β.re) ^ 2 + (τ - β.im) ^ 2 < r ^ 2
  linarith

private theorem w734706 {β : ℂ} {r x t : ℝ} (hT : (⟨x, t⟩ : ℂ) ∈ ball β r) :
    ∃ s, |t - β.im| < s ∧ (x - β.re) ^ 2 + s ^ 2 < r ^ 2 := by
  have h : (x - β.re) ^ 2 + (t - β.im) ^ 2 < r ^ 2 := w934772 hT
  have h' : |t - β.im| < √(r ^ 2 - (x - β.re) ^ 2) := by
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs]; linarith
  obtain ⟨s, hs1, w344415⟩ := exists_between h'
  refine ⟨s, hs1, ?_⟩
  have hs0 : 0 ≤ s := (abs_nonneg _).trans hs1.le
  have := (Real.lt_sqrt hs0).mp w344415
  linarith

private theorem w998153 {α : Type*} {R : α → α → Prop} (hR : Equivalence R) (σ : Equiv.Perm α)
    (w424931 : ∀ i, R i (σ i)) {i i' : α} (h : σ.SameCycle i i') : R i i' := by
  obtain ⟨n, rfl⟩ := h
  induction n using Int.induction_on with
  | zero => simpa using hR.refl i
  | succ n ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact hR.trans ih (w424931 _)
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    have := w424931 (σ⁻¹ ((σ ^ (-(n : ℤ))) i))
    rw [w064186] at this
    exact hR.trans ih (hR.symm this)

private theorem w201838 {u : w209440 k d} {a b h h' r : ℝ} {β : ℂ}
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → w799124 u x t)
    (w046396 : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {T y : ℂ} (hT : T ∈ ball β r)
    (w713276 : T ≠ β) (hy : (u.F T).IsRoot y) : (T, y) ∈ u.w482450 (ball β r \ {β}) := by
  refine ⟨⟨hT, w713276⟩, ?_, hy⟩
  obtain ⟨w795422, w588651⟩ := w046396 T hT
  have := hreg T.re (Ioo_subset_Icc_self w795422) T.im (by
    by_cases hx : T.re = β.re
    · exact Or.inr ⟨Ioo_subset_Icc_self w588651, fun hi => w713276 (Complex.ext hx hi)⟩
    · exact Or.inl hx)
  simpa [w799124] using this

private theorem w540049 (S : Frame k d) {u : w209440 k d} {a b h h' r : ℝ} {β : ℂ}
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → w799124 u x t)
    (w046396 : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {y τ₁ τ₂ : ℝ} (hy : y ≠ β.re)
    (hτ : τ₁ ≤ τ₂) (w340144 : ∀ τ ∈ Icc τ₁ τ₂, (⟨y, τ⟩ : ℂ) ∈ ball β r) (i : Fin k) :
    connectedComponentIn (u.w482450 (ball β r \ {β})) (⟨y, τ₁⟩, S.Y i (u, y, τ₁)) =
      connectedComponentIn (u.w482450 (ball β r \ {β})) (⟨y, τ₂⟩, S.Y i (u, y, τ₂)) := by
  have w382367 : y ∈ Icc a b := Ioo_subset_Icc_self (w046396 _ (w340144 τ₁ ⟨le_rfl, hτ⟩)).1
  have hl : ∀ t, w799124 u y t := fun t => hreg y w382367 t (Or.inl hy)
  apply connectedComponentIn_eq
  have hP : IsPreconnected ((fun τ : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc τ₁ τ₂) :=
    isPreconnected_Icc.image _ (w407389 y).continuousOn
  have hc : ContinuousOn (fun T : ℂ => S.Y i (u, T.re, T.im)) ((fun τ : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc τ₁ τ₂) := by
    rintro _ ⟨τ, -, rfl⟩
    exact (w164213 S u (T := ⟨y, τ⟩) hl i).continuousWithinAt
  have hm : ∀ T ∈ (fun τ : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc τ₁ τ₂,
      (T, S.Y i (u, T.re, T.im)) ∈ u.w482450 (ball β r \ {β}) := by
    rintro _ ⟨τ, hτ', rfl⟩
    exact w201838 hreg w046396 (w340144 τ hτ') (fun he => hy (congrArg Complex.re he)) (w595459 S u hl i)
  exact w173207 hP hc hm ⟨τ₁, ⟨le_rfl, hτ⟩, rfl⟩ ⟨τ₂, ⟨hτ, le_rfl⟩, rfl⟩

private theorem w206854 (S : Frame k d) {u : w209440 k d} {a b h h' r : ℝ} {β : ℂ}
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → w799124 u x t)
    (w046396 : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {x₁ x₂ τ : ℝ} (hadm : w668408 u x₁ x₂ τ)
    (hτ : τ ≠ β.im) (w340144 : ∀ y ∈ Icc x₁ x₂, (⟨y, τ⟩ : ℂ) ∈ ball β r) (i : Fin k) :
    connectedComponentIn (u.w482450 (ball β r \ {β})) (⟨x₁, τ⟩, S.Y i (u, x₁, τ)) =
      connectedComponentIn (u.w482450 (ball β r \ {β})) (⟨x₂, τ⟩, S.Y (S.M u x₁ x₂ τ i) (u, x₂, τ)) := by
  obtain ⟨η, hη, w432456, h₁, h₂⟩ := S.cross u x₁ x₂ τ i hadm
  apply connectedComponentIn_eq
  have hP : IsPreconnected ((fun y : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc x₁ x₂) :=
    isPreconnected_Icc.image _ (w105037 τ).continuousOn
  have hc : ContinuousOn (fun T : ℂ => η T.re) ((fun y : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc x₁ x₂) :=
    hη.comp Complex.continuous_re.continuousOn (by rintro _ ⟨y, hy, rfl⟩; exact hy)
  have hm : ∀ T ∈ (fun y : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc x₁ x₂,
      (T, η T.re) ∈ u.w482450 (ball β r \ {β}) := by
    rintro _ ⟨y, hy, rfl⟩
    exact w201838 hreg w046396 (w340144 y hy) (fun he => hτ (congrArg Complex.im he)) (w432456 y hy)
  have key : ((⟨x₂, τ⟩ : ℂ), η x₂) ∈ connectedComponentIn (u.w482450 (ball β r \ {β})) (⟨x₁, τ⟩, η x₁) :=
    w173207 hP hc hm ⟨x₁, ⟨le_rfl, hadm.1⟩, rfl⟩ ⟨x₂, ⟨hadm.1, le_rfl⟩, rfl⟩
  rw [h₁, h₂] at key
  exact key

theorem w386442 (hC : w348369) (S : Frame k d)
    (u : w209440 k d) {a b h h' r : ℝ} {β : ℂ} (hk : 0 < k) (w795422 : β.re ∈ Ioo a b)
    (w588651 : β.im ∈ Ioo h h')
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → w799124 u x t)
    (w046396 : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {x t : ℝ} (hx : x < β.re)
    (hT : (⟨x, t⟩ : ℂ) ∈ ball β r) {j j' : Fin k}
    (hj : ((S.M u a b h)⁻¹ * S.M u a b h').SameCycle j j') :
    (⟨x, t⟩, S.Y j' (u, x, t)) ∈ connectedComponentIn (u.w482450 (ball β r \ {β})) (⟨x, t⟩, S.Y j (u, x, t)) := by
  have hr : 0 ≤ r := (dist_nonneg.trans_lt (mem_ball.mp hT)).le
  obtain ⟨s, w082701, w335074⟩ := w734706 hT
  have hs : 0 < s := (abs_nonneg _).trans_lt w082701
  have ht := abs_lt.mp w082701
  set x₂ := 2 * β.re - x with hx₂
  have hmem : ∀ y ∈ Icc x x₂, ∀ τ ∈ Icc (β.im - s) (β.im + s), (⟨y, τ⟩ : ℂ) ∈ ball β r :=
    fun y hy τ hτ => w283633 (ε := β.re - x) (s := s) hr (by nlinarith)
      (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩) (abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  have hb1 := w046396 _ (hmem x ⟨le_rfl, by linarith⟩ (β.im - s) ⟨le_rfl, by linarith⟩)
  have hb2 := w046396 _ (hmem x₂ ⟨by linarith, le_rfl⟩ (β.im + s) ⟨by linarith, le_rfl⟩)
  obtain ⟨hadm₁, hM₁⟩ := w794933 hC S u hk w795422 w588651 hreg (x₁ := x) (x₂ := x₂) (t := β.im - s)
    hb1.1.1.le hx (by linarith) hb2.1.2.le hb1.2.1.le (by linarith)
  obtain ⟨hadm₂, hM₂⟩ := w760378 hC S u hk w795422 w588651 hreg (x₁ := x) (x₂ := x₂) (t := β.im + s)
    hb1.1.1.le hx (by linarith) hb2.1.2.le (by linarith) hb2.2.2.le
  have w288221 : x ≠ β.re := hx.ne
  have w164736 : x₂ ≠ β.re := by linarith
  have step : ∀ i, connectedComponentIn (u.w482450 (ball β r \ {β})) (⟨x, t⟩, S.Y i (u, x, t)) =
      connectedComponentIn (u.w482450 (ball β r \ {β}))
        (⟨x, t⟩, S.Y (((S.M u a b h')⁻¹ * S.M u a b h) i) (u, x, t)) := by
    intro i
    have e1 := w540049 S hreg w046396 w288221 (τ₁ := β.im - s) (τ₂ := t) (by linarith)
      (fun τ hτ => hmem x ⟨le_rfl, by linarith⟩ τ ⟨hτ.1, by linarith [hτ.2]⟩) i
    have e2 := w206854 S hreg w046396 hadm₁ (by linarith)
      (fun y hy => hmem y hy _ ⟨le_rfl, by linarith⟩) i
    rw [hM₁] at e2
    have w694113 := w540049 S hreg w046396 w164736 (τ₁ := β.im - s) (τ₂ := β.im + s) (by linarith)
      (fun τ hτ => hmem x₂ ⟨by linarith, le_rfl⟩ τ hτ) (S.M u a b h i)
    have w033666 := w206854 S hreg w046396 hadm₂ (by linarith)
      (fun y hy => hmem y hy _ ⟨by linarith, le_rfl⟩) ((S.M u a b h')⁻¹ (S.M u a b h i))
    rw [hM₂, w064186] at w033666
    have w574061 := w540049 S hreg w046396 w288221 (τ₁ := t) (τ₂ := β.im + s) (by linarith)
      (fun τ hτ => hmem x ⟨le_rfl, by linarith⟩ τ ⟨by linarith [hτ.1], hτ.2⟩)
      ((S.M u a b h')⁻¹ (S.M u a b h i))
    rw [← e1, e2, w694113, ← w033666, ← w574061]
    rfl
  have hj' : ((S.M u a b h')⁻¹ * S.M u a b h).SameCycle j j' := by
    rw [← Equiv.Perm.sameCycle_inv, mul_inv_rev, inv_inv]; exact hj
  have hR := w998153 (R := fun i i' => connectedComponentIn (u.w482450 (ball β r \ {β}))
      (⟨x, t⟩, S.Y i (u, x, t)) = connectedComponentIn (u.w482450 (ball β r \ {β})) (⟨x, t⟩, S.Y i' (u, x, t)))
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ _ step hj'
  have hl : ∀ τ, w799124 u x τ := fun τ => hreg x (Ioo_subset_Icc_self hb1.1) τ (Or.inl w288221)
  rw [hR]
  exact mem_connectedComponentIn (w201838 hreg w046396 hT (fun he => w288221 (congrArg Complex.re he))
    (w595459 S u hl j'))

theorem w726311 (hC : w348369) (S : Frame k d)
    (u : w209440 k d) {a b h h' r : ℝ} {β : ℂ} (hk : 0 < k) (w795422 : β.re ∈ Ioo a b)
    (w588651 : β.im ∈ Ioo h h')
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → w799124 u x t)
    (w046396 : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {x t : ℝ} (hx : β.re < x)
    (hT : (⟨x, t⟩ : ℂ) ∈ ball β r) {j j' : Fin k}
    (hj : (S.M u a b h' * (S.M u a b h)⁻¹).SameCycle j j') :
    (⟨x, t⟩, S.Y j' (u, x, t)) ∈ connectedComponentIn (u.w482450 (ball β r \ {β})) (⟨x, t⟩, S.Y j (u, x, t)) := by
  have hr : 0 ≤ r := (dist_nonneg.trans_lt (mem_ball.mp hT)).le
  obtain ⟨s, w082701, w335074⟩ := w734706 hT
  have hs : 0 < s := (abs_nonneg _).trans_lt w082701
  have ht := abs_lt.mp w082701
  set x₁ := 2 * β.re - x with hx₁
  have hmem : ∀ y ∈ Icc x₁ x, ∀ τ ∈ Icc (β.im - s) (β.im + s), (⟨y, τ⟩ : ℂ) ∈ ball β r :=
    fun y hy τ hτ => w283633 (ε := x - β.re) (s := s) hr (by nlinarith)
      (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩) (abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  have hb1 := w046396 _ (hmem x₁ ⟨le_rfl, by linarith⟩ (β.im - s) ⟨le_rfl, by linarith⟩)
  have hb2 := w046396 _ (hmem x ⟨by linarith, le_rfl⟩ (β.im + s) ⟨by linarith, le_rfl⟩)
  obtain ⟨hadm₁, hM₁⟩ := w794933 hC S u hk w795422 w588651 hreg (x₁ := x₁) (x₂ := x) (t := β.im - s)
    hb1.1.1.le (by linarith) hx hb2.1.2.le hb1.2.1.le (by linarith)
  obtain ⟨hadm₂, hM₂⟩ := w760378 hC S u hk w795422 w588651 hreg (x₁ := x₁) (x₂ := x) (t := β.im + s)
    hb1.1.1.le (by linarith) hx hb2.1.2.le (by linarith) hb2.2.2.le
  have w288221 : x ≠ β.re := hx.ne'
  have w392266 : x₁ ≠ β.re := by linarith
  have step : ∀ i, connectedComponentIn (u.w482450 (ball β r \ {β})) (⟨x, t⟩, S.Y i (u, x, t)) =
      connectedComponentIn (u.w482450 (ball β r \ {β}))
        (⟨x, t⟩, S.Y ((S.M u a b h' * (S.M u a b h)⁻¹) i) (u, x, t)) := by
    intro i
    have e1 := w540049 S hreg w046396 w288221 (τ₁ := β.im - s) (τ₂ := t) (by linarith)
      (fun τ hτ => hmem x ⟨by linarith, le_rfl⟩ τ ⟨hτ.1, by linarith [hτ.2]⟩) i
    have e2 := w206854 S hreg w046396 hadm₁ (by linarith)
      (fun y hy => hmem y hy _ ⟨le_rfl, by linarith⟩) ((S.M u a b h)⁻¹ i)
    rw [hM₁, w064186] at e2
    have w694113 := w540049 S hreg w046396 w392266 (τ₁ := β.im - s) (τ₂ := β.im + s) (by linarith)
      (fun τ hτ => hmem x₁ ⟨le_rfl, by linarith⟩ τ hτ) ((S.M u a b h)⁻¹ i)
    have w033666 := w206854 S hreg w046396 hadm₂ (by linarith)
      (fun y hy => hmem y hy _ ⟨by linarith, le_rfl⟩) ((S.M u a b h)⁻¹ i)
    rw [hM₂] at w033666
    have w574061 := w540049 S hreg w046396 w288221 (τ₁ := t) (τ₂ := β.im + s) (by linarith)
      (fun τ hτ => hmem x ⟨by linarith, le_rfl⟩ τ ⟨by linarith [hτ.1], hτ.2⟩)
      (S.M u a b h' ((S.M u a b h)⁻¹ i))
    rw [← e1, ← e2, w694113, w033666, ← w574061]
    rfl
  have hR := w998153 (R := fun i i' => connectedComponentIn (u.w482450 (ball β r \ {β}))
      (⟨x, t⟩, S.Y i (u, x, t)) = connectedComponentIn (u.w482450 (ball β r \ {β})) (⟨x, t⟩, S.Y i' (u, x, t)))
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ _ step hj
  have hl : ∀ τ, w799124 u x τ := fun τ => hreg x (Ioo_subset_Icc_self hb2.1) τ (Or.inl w288221)
  rw [hR]
  exact mem_connectedComponentIn (w201838 hreg w046396 hT (fun he => w288221 (congrArg Complex.re he))
    (w595459 S u hl j'))

end w439130.w705092.w823593.w459383
