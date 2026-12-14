import P.M45110

noncomputable section

open Metric Set Filter Topology

namespace w439130.w772194.v795747.w165641

variable {N M : ℕ}

theorem w780592 {S : Set (v506607 M)} {L : ℝ} {p q : v506607 M} (hpq : v887503 S L p q) {c : ℂ}
    (hc : c ≠ 0) : v887503 S L p (c • q) := by
  induction hpq with
  | refl p c' hc' => rw [smul_smul]; exact v887503.refl p _ (mul_ne_zero hc hc')
  | step L p X a c' hX w356625 ha hc' hch _ =>
    rw [smul_smul]; exact v887503.step L p X a _ hX w356625 ha (mul_ne_zero hc hc') hch

theorem w625577 {S : Set (v506607 M)} {L L' : ℝ} {p q r : v506607 M} (h₁ : v887503 S L p q)
    (h₂ : v887503 S L' q r) : v887503 S (L + L') p r := by
  induction h₂ with
  | refl q c hc => simpa using w780592 h₁ hc
  | step L' q X a c hX w356625 ha hc _ ih =>
    rw [← add_assoc]; exact v887503.step _ p X a c hX w356625 ha hc (ih h₁)

theorem w123481 {S : Set (v506607 M)} (X : ℂ → v506607 M) (hX : DifferentiableOn ℂ X (ball 0 1))
    (w356625 : ∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) {a c : ℂ} (ha : ‖a‖ < 1) (hc : c ≠ 0) :
    v887503 S (Real.log ((1 + ‖a‖) / (1 - ‖a‖))) (X 0) (c • X a) := by
  have h0 : v887503 S 0 (X 0) (X 0) := by simpa using v887503.refl (S := S) (X 0) 1 one_ne_zero
  simpa using v887503.step _ (X 0) X a c hX w356625 ha hc h0

theorem w014960 {n : ℕ} {C : Cone N n} {S : Set (v506607 M)}
    (w961691 : ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S)
    {A : v506607 N → v506607 M} (hA : Differentiable ℂ A) {U : Set (v506607 N)}
    (w001722 : ∀ x ∈ C.w715738 ∩ U, A x ∈ S) {χ : v506607 n → v506607 N} {R : ℝ} (hR : 0 < R)
    (hχ : ∀ t ∈ ball (0 : v506607 n) R, DifferentiableAt ℂ χ t ∧ χ t ∈ C.w715738 ∩ U)
    {t₁ t₂ : v506607 n} (h₁ : t₁ ∈ ball (0 : v506607 n) (R / 4)) (h₂ : t₂ ∈ ball (0 : v506607 n) (R / 4))
    {k c : ℂ} (hk : k ≠ 0) (hc : c ≠ 0) :
    v887503 S (Real.log ((1 + 2 * ‖t₂ - t₁‖ / R) / (1 - 2 * ‖t₂ - t₁‖ / R))) (k • A (χ t₁))
      (c • A (χ t₂)) := by
  rcases eq_or_ne t₁ t₂ with rfl | w713276
  · have h0 := v887503.refl (S := S) (k • A (χ t₁)) (c / k) (div_ne_zero hc hk)
    rw [smul_smul, div_mul_cancel₀ c hk] at h0
    simpa using h0
  set w396367 := t₂ - t₁ with w223204
  have hd : 0 < ‖w396367‖ := norm_pos_iff.2 (sub_ne_zero.2 w713276.symm)
  set u : v506607 n := ((R / (2 * ‖w396367‖) : ℝ) : ℂ) • w396367 with hu
  have w247376 : ‖u‖ = R / 2 := by
    rw [hu, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hmem : ∀ z ∈ ball (0 : ℂ) 1, t₁ + z • u ∈ ball (0 : v506607 n) R := by
    intro z hz
    rw [mem_ball_zero_iff] at hz h₁ ⊢
    calc ‖t₁ + z • u‖ ≤ ‖t₁‖ + ‖z‖ * ‖u‖ := (norm_add_le _ _).trans (by rw [norm_smul])
      _ < R / 4 + R / 2 := add_lt_add_of_lt_of_le h₁ (by rw [w247376]; nlinarith [norm_nonneg z])
      _ < R := by linarith
  set D : ℂ → v506607 M := fun z => k • A (χ (t₁ + z • u)) with w134855
  have hD : DifferentiableOn ℂ D (ball 0 1) := fun z hz =>
    (((hA _).comp z ((hχ _ (hmem z hz)).1.comp z (by fun_prop))).const_smul k).differentiableWithinAt
  have w868476 : ∀ z ∈ ball (0 : ℂ) 1, D z ∈ S := fun z hz =>
    w961691 _ (w001722 _ (hχ _ (hmem z hz)).2) k hk
  set s : ℝ := 2 * ‖w396367‖ / R with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s < 1 := by
    rw [mem_ball_zero_iff] at h₁ h₂
    rw [hs, div_lt_one hR]
    linarith [norm_sub_le t₂ t₁]
  have hns : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs0]
  have hch := w123481 D hD w868476 (a := (s : ℂ)) (c := c / k) (by rwa [hns])
    (div_ne_zero hc hk)
  have w905690 : (s : ℂ) • u = w396367 := by
    rw [hu, smul_smul, ← Complex.ofReal_mul, show s * (R / (2 * ‖w396367‖)) = 1 by
      rw [hs]; field_simp, Complex.ofReal_one, one_smul]
  have hD0 : D 0 = k • A (χ t₁) := by simp [D]
  have w838079 : (c / k) • D s = c • A (χ t₂) := by
    simp only [D]
    rw [w905690, w223204, add_sub_cancel, smul_smul, div_mul_cancel₀ c hk]
  rw [hns, hD0, w838079] at hch
  exact hch

theorem w959881 (w686387 : w889430) {n : ℕ} {C : Cone N n} {S : Set (v506607 M)}
    (w961691 : ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S) {A : v506607 N → v506607 M} {d : ℕ} (hA : Differentiable ℂ A)
    (hAs : ∀ (c : ℂ) x, A (c • x) = c ^ d • A x) {U : Set (v506607 N)} (hU : IsOpen U)
    (w001722 : ∀ x ∈ C.w715738 ∩ U, A x ∈ S) {x₀ : v506607 N} (hx₀ : x₀ ∈ C.w715738) (w310719 : x₀ ∈ U) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ x in 𝓝[C.w715738] x₀, ∀ c : ℂ, c ≠ 0 →
      (∃ L < η, v887503 S L (A x₀) (c • A x)) ∧ ∃ L < η, v887503 S L (A x) (c • A x₀) := by
  obtain ⟨V, hV⟩ := ((w686387 N n C).2.2 x₀ hx₀).2.1
  obtain ⟨χ, w859501, w560890, hfr⟩ := ((w686387 N n C).2.2 x₀ hx₀).2.2.2.1 V hV
  have w549795 : χ 0 = x₀ := by simpa [w926074] using congrFun w560890 0
  have hcov := ((w686387 N n C).2.2 x₀ hx₀).2.2.2.2 χ 0 w859501 w549795 hfr
  have w000881 : ∀ᶠ t in 𝓝 (0 : v506607 n), DifferentiableAt ℂ χ t ∧ χ t ∈ C.w715738 ∩ U := by
    filter_upwards [w859501.eventually_analyticAt, hfr,
      w859501.continuousAt.preimage_mem_nhds (hU.mem_nhds (w549795 ▸ w310719))] with t h1 h2 h3
    exact ⟨h1.differentiableAt, h2.1, h3⟩
  obtain ⟨R, hR, hRb⟩ := Metric.eventually_nhds_iff_ball.1 w000881
  have hfc : ContinuousAt (fun s : ℝ => Real.log ((1 + s) / (1 - s))) 0 := by
    refine ContinuousAt.log ?_ ?_
    · exact (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id)
        (by norm_num)
    · norm_num
  obtain ⟨δ₀, hδ₀, w064512⟩ := Metric.continuousAt_iff.1 hfc η hη
  set r := min (R / 4) (δ₀ * R / 4) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  have hlen : ∀ t₁ t₂ : v506607 n, ‖t₂ - t₁‖ < 2 * r →
      Real.log ((1 + 2 * ‖t₂ - t₁‖ / R) / (1 - 2 * ‖t₂ - t₁‖ / R)) < η := by
    intro t₁ t₂ ht
    have hs : dist (2 * ‖t₂ - t₁‖ / R) 0 < δ₀ := by
      rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity), div_lt_iff₀ hR]
      nlinarith [min_le_right (R / 4) (δ₀ * R / 4)]
    have h1 := w064512 hs
    rw [Real.dist_eq] at h1
    simp only [add_zero, sub_zero, div_one, Real.log_one] at h1
    exact (le_abs_self _).trans_lt h1
  have w408943 : (0 : v506607 n) ∈ ball (0 : v506607 n) r := mem_ball_self hr0
  have hsub : ball (0 : v506607 n) r ⊆ ball 0 (R / 4) := ball_subset_ball (min_le_left _ _)
  have hd : ∀ t₁ ∈ ball (0 : v506607 n) r, ∀ t₂ ∈ ball (0 : v506607 n) r, ‖t₂ - t₁‖ < 2 * r := by
    intro t₁ h₁ t₂ h₂
    rw [mem_ball_zero_iff] at h₁ h₂
    linarith [norm_sub_le t₂ t₁]
  filter_upwards [hcov (ball 0 r) (ball_mem_nhds 0 hr0), self_mem_nhdsWithin] with x hx hxC
  obtain ⟨t, ht, c', rfl⟩ := hx
  intro c hc
  have hc' : c' ≠ 0 := by
    rintro rfl
    exact hxC.1 (zero_smul _ _)
  rw [hAs]
  refine ⟨⟨_, hlen 0 t (hd 0 w408943 t ht), ?_⟩, ⟨_, hlen t 0 (hd t ht 0 w408943), ?_⟩⟩
  · have h1 := w014960 w961691 hA w001722 hR hRb (hsub w408943) (hsub ht) one_ne_zero
      (mul_ne_zero hc (pow_ne_zero d hc'))
    rwa [one_smul, w549795, ← smul_smul] at h1
  · have h1 := w014960 w961691 hA w001722 hR hRb (hsub ht) (hsub w408943) (pow_ne_zero d hc') hc
    rwa [w549795] at h1

end w439130.w772194.v795747.w165641
