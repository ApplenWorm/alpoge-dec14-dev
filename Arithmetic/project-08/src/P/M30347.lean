module
public import P.M48646

public section

namespace w387988.w875162.w044109

open w351061 WeierstrassCurve.Affine

variable {W : WeierstrassCurve ℂ} {L : PeriodPair}

private noncomputable def w462664 (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  L.weierstrassP z - W.b₂ / 12

private noncomputable def w950621 (W : WeierstrassCurve ℂ) (L : PeriodPair) (s z : ℂ) : ℂ :=
  (s * L.derivWeierstrassP z - W.a₁ * w462664 W L z - W.a₃) / 2

private lemma w784302 (hL : w266749 W L) {z : ℂ} (hz : z ∉ L.lattice) {s : ℂ}
    (hs : s ^ 2 = 1) : W.toAffine.Equation (w462664 W L z) (w950621 W L s z) := by
  have h := L.derivWeierstrassP_sq z hz
  rw [WeierstrassCurve.Affine.equation_iff]
  obtain ⟨h2, h3⟩ := hL
  simp only [w950621, w462664, WeierstrassCurve.b₂, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆] at h2 h3 ⊢
  linear_combination (1 / 4) * L.derivWeierstrassP z ^ 2 * hs + (1 / 4) * h
    - (L.weierstrassP z / 4) * h2 - (1 / 4) * h3

private lemma w362750 (s z : ℂ) :
    W.toAffine.negY (w462664 W L z) (w950621 W L s z) = w950621 W L (-s) z := by
  simp only [WeierstrassCurve.Affine.negY, w950621]
  ring

private lemma w088846 (hL : w266749 W L) {φ : ℂ →+ W.toAffine.Point}
    (w441061 : ∀ z, φ z = 0 ↔ z ∈ L.lattice)
    (hx : ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12) {z : ℂ}
    (hz : z ∉ L.lattice) :
    ∃ s : ℂ, s ^ 2 = 1 ∧ ∃ h, φ z = .some (w462664 W L z) (w950621 W L s z) h := by
  rcases hφ : φ z with _ | ⟨x, y, h⟩
  · exact absurd ((w441061 z).1 hφ) hz
  · have hxz : x = w462664 W L z := by simpa [hφ, Point.xRep, w462664] using hx z hz
    subst hxz
    rcases Y_eq_of_X_eq h.1 (w784302    hL hz (s := 1) (one_pow 2)) rfl with hy | hy
    · subst hy
      exact ⟨1, one_pow 2, h, rfl⟩
    · rw [w362750] at hy
      subst hy
      exact ⟨-1, by norm_num, h, rfl⟩

section Group

variable (hL : w266749 W L) {φ : ℂ →+ W.toAffine.Point}
  (w441061 : ∀ z, φ z = 0 ↔ z ∈ L.lattice)
  (hx : ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12)
include hL w441061 hx

private lemma w554274 {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hm : z - w ∉ L.lattice) (hp : z + w ∉ L.lattice) : w462664 W L z ≠ w462664 W L w := by
  intro he
  obtain ⟨s, -, h, hs⟩ := w088846 hL w441061 hx hz
  obtain ⟨t, -, h', ht⟩ := w088846 hL w441061 hx hw
  rcases (Point.X_eq_iff (h₁ := h) (h₂ := h')).1 he with e | e
  · exact hm ((w441061 _).1 (by rw [map_sub, hs, ht, e, sub_self]))
  · exact hp ((w441061 _).1 (by rw [map_add, hs, ht, e, neg_add_cancel]))

private lemma v199254 {z : ℂ} (hz : z ∉ L.lattice) (h2 : z + z ∈ L.lattice) :
    L.derivWeierstrassP z = 0 := by
  obtain ⟨s, w344415, h, hs⟩ := w088846 hL w441061 hx hz
  have e : φ z = -φ z := eq_neg_of_add_eq_zero_left (by rw [← map_add]; exact (w441061 _).2 h2)
  rw [hs, Point.neg_some, Point.some.injEq, w362750] at e
  have hy := e.2
  simp only [w950621] at hy
  have hQ : s * L.derivWeierstrassP z = 0 := by linear_combination hy
  linear_combination s * hQ - L.derivWeierstrassP z * w344415

private lemma w287788 {z : ℂ} (hz : z ∉ L.lattice) (h2 : z + z ∉ L.lattice) :
    L.derivWeierstrassP z ≠ 0 := by
  intro h0
  obtain ⟨s, -, h, hs⟩ := w088846 hL w441061 hx hz
  refine h2 ((w441061 _).1 ?_)
  rw [map_add, hs]
  refine Point.add_self_of_Y_eq ?_
  rw [w362750]
  simp only [w950621, h0, mul_zero]

private lemma w273326 {z w s t : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hm : z - w ∉ L.lattice) (hp : z + w ∉ L.lattice) {h h'}
    (hs : φ z = .some (w462664 W L z) (w950621 W L s z) h)
    (ht : φ w = .some (w462664 W L w) (w950621 W L t w) h') :
    (L.weierstrassP (z + w) - L.weierstrassP (z - w)) * (L.weierstrassP z - L.weierstrassP w) ^ 2 =
      -(s * t * L.derivWeierstrassP z * L.derivWeierstrassP w) := by
  have w713276 := w554274 hL w441061 hx hz hw hm hp
  have e1 := hx _ hp
  have e2 := hx _ hm
  rw [map_add, hs, ht, Point.add_of_X_ne w713276] at e1
  rw [map_sub, sub_eq_add_neg, hs, ht, Point.neg_some, Point.add_of_X_ne w713276] at e2
  simp only [Point.xRep, Matrix.cons_val_zero, slope_of_X_ne w713276, addX] at e1 e2
  have hd : w462664 W L z - w462664 W L w ≠ 0 := sub_ne_zero.2 w713276
  generalize hl₁ : (w950621 W L s z - w950621 W L t w) / (w462664 W L z - w462664 W L w) = l₁
    at e1
  generalize hl₂ : (w950621 W L s z - W.toAffine.negY (w462664 W L w) (w950621 W L t w)) /
    (w462664 W L z - w462664 W L w) = l₂ at e2
  rw [div_eq_iff hd] at hl₁ hl₂
  rw [w362750] at hl₂
  simp only [w950621, w462664] at hl₁ hl₂ e1 e2 hd ⊢
  linear_combination (-(L.weierstrassP z - L.weierstrassP w) ^ 2) * e1
    + (L.weierstrassP z - L.weierstrassP w) ^ 2 * e2
    - ((s * L.derivWeierstrassP z - t * L.derivWeierstrassP w) / 2
      + (L.weierstrassP z - L.weierstrassP w) * (l₁ + W.a₁ / 2)) * hl₁
    + ((s * L.derivWeierstrassP z + t * L.derivWeierstrassP w) / 2
      + (L.weierstrassP z - L.weierstrassP w) * (l₂ + W.a₁ / 2)) * hl₂

end Group

private def w544684 (L : PeriodPair) (w : ℂ) : Set ℂ :=
  {z | z ∈ L.lattice ∨ z - w ∈ L.lattice ∨ z + w ∈ L.lattice ∨ z + z ∈ L.lattice}

private lemma w761312 (w : ℂ) : (w544684 L w).Countable := by
  have hL : (L.lattice : Set ℂ).Countable :=
    Set.countable_coe_iff.1 (countable_of_Lindelof_of_discrete (X := L.lattice))
  refine (hL.union ((hL.image (· + w)).union ((hL.image (· - w)).union (hL.image (· / 2))))).mono ?_
  rintro z (h | h | h | h)
  · exact .inl h
  · exact .inr (.inl ⟨z - w, h, by ring⟩)
  · exact .inr (.inr (.inl ⟨z + w, h, by ring⟩))
  · exact .inr (.inr (.inr ⟨z + z, h, by ring⟩))

private lemma w153557 (w : ℂ) : IsConnected (w544684 L w)ᶜ :=
  (w761312 w).isConnected_compl_of_one_lt_rank (by simp)

section Group

variable (hL : w266749 W L) {φ : ℂ →+ W.toAffine.Point}
  (w441061 : ∀ z, φ z = 0 ↔ z ∈ L.lattice)
  (hx : ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12)
include hL w441061 hx

private lemma w166414 {w : ℂ} (hw : w ∉ L.lattice) (w503105 : w + w ∉ L.lattice) {a b w537118 w582664 : ℂ}
    (ha : a ∈ (w544684 L w)ᶜ) (hb : b ∈ (w544684 L w)ᶜ) {h h'}
    (hsa : φ a = .some (w462664 W L a) (w950621 W L w537118 a) h)
    (w718680 : φ b = .some (w462664 W L b) (w950621 W L w582664 b) h') : w537118 = w582664 := by
  obtain ⟨t, w342257, h₀, ht⟩ := w088846 hL w441061 hx hw
  have w662433 := w287788 hL w441061 hx hw w503105
  have w455385 : ∀ {z}, z ∈ (w544684 L w)ᶜ →
      z ∉ L.lattice ∧ z - w ∉ L.lattice ∧ z + w ∉ L.lattice ∧ z + z ∉ L.lattice := by
    intro z hz
    simpa [w544684, not_or] using hz
  let f : ℂ → ℂ := fun z => -((L.weierstrassP (z + w) - L.weierstrassP (z - w)) *
    (L.weierstrassP z - L.weierstrassP w) ^ 2) / L.derivWeierstrassP z
  have hf : ∀ {z s : ℂ} {h''}, z ∈ (w544684 L w)ᶜ →
      φ z = .some (w462664 W L z) (w950621 W L s z) h'' → f z = s * t * L.derivWeierstrassP w := by
    intro z s h'' hz hs
    obtain ⟨w922698, hz2, hz3, w188328⟩ := w455385 hz
    have hQ := w287788 hL w441061 hx w922698 w188328
    simp only [f, w273326 hL w441061 hx w922698 hw hz2 hz3 hs ht, neg_neg]
    field_simp
  have hcont : ContinuousOn f (w544684 L w)ᶜ := by
    have hP := L.differentiableOn_weierstrassP.continuousOn
    have hQ := L.differentiableOn_derivWeierstrassP.continuousOn
    refine ContinuousOn.div (ContinuousOn.neg (ContinuousOn.mul ?_ ((?_ : ContinuousOn _ _).pow 2)))
      (hQ.mono fun z hz => (w455385 hz).1) fun z hz => w287788 hL w441061 hx (w455385 hz).1 (w455385 hz).2.2.2
    · exact (hP.comp (continuousOn_id.add continuousOn_const) fun z hz => (w455385 hz).2.2.1).sub
        (hP.comp (continuousOn_id.sub continuousOn_const) fun z hz => (w455385 hz).2.1)
    · exact (hP.mono fun z hz => (w455385 hz).1).sub continuousOn_const
  have hsq : Set.EqOn (f ^ 2) ((fun _ => L.derivWeierstrassP w) ^ 2) (w544684 L w)ᶜ := by
    intro z hz
    obtain ⟨s, w344415, h'', hs⟩ := w088846 hL w441061 hx (w455385 hz).1
    simp only [Pi.pow_apply, hf hz hs]
    linear_combination (t ^ 2 * L.derivWeierstrassP w ^ 2) * w344415 + L.derivWeierstrassP w ^ 2 * w342257
  have key : f a = f b := by
    rcases (w153557 w).isPreconnected.eq_or_eq_neg_of_sq_eq hcont continuousOn_const
      hsq fun _ => w662433 with e | e
    · rw [e ha, e hb]
    · rw [e ha, e hb]
      rfl
  rw [hf ha hsa, hf hb w718680] at key
  have w846707 : t ≠ 0 := by rintro rfl; norm_num at w342257
  exact mul_right_cancel₀ w846707 (mul_right_cancel₀ w662433 key)

private lemma w676109 {a b w537118 w582664 : ℂ} (ha : a ∉ L.lattice) (w158765 : a + a ∉ L.lattice)
    (hb : b ∉ L.lattice) (hb2 : b + b ∉ L.lattice) {h h'}
    (hsa : φ a = .some (w462664 W L a) (w950621 W L w537118 a) h)
    (w718680 : φ b = .some (w462664 W L b) (w950621 W L w582664 b) h') : w537118 = w582664 := by
  obtain ⟨u, hu⟩ := (((w761312 (L := L) a).union (w761312 b)).isConnected_compl_of_one_lt_rank
    (by simp)).nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, w544684, Set.mem_ofPred_eq, not_or] at hu
  obtain ⟨⟨hu1, hua, w110145, hu2⟩, -, w108786, w122337, -⟩ := hu
  have hmem : ∀ {c}, c ∉ L.lattice → c + c ∉ L.lattice → u - c ∉ L.lattice → u + c ∉ L.lattice →
      c ∈ (w544684 L u)ᶜ := by
    intro c hc w009678 hm hp
    simp only [Set.mem_compl_iff, w544684, Set.mem_ofPred_eq, not_or]
    refine ⟨hc, fun h => hm ?_, fun h => hp ?_, w009678⟩
    · simpa using L.lattice.neg_mem h
    · rwa [add_comm]
  exact w166414 hL w441061 hx hu1 hu2 (hmem ha w158765 hua w110145) (hmem hb hb2 w108786 w122337) hsa w718680

end Group

private lemma w188612 (hL : w266749 W L) {φ : ℂ →+ W.toAffine.Point}
    (hsurj : Function.Surjective φ) (w441061 : ∀ z, φ z = 0 ↔ z ∈ L.lattice)
    (hx : ∀ z ∉ L.lattice, (φ z).xRep 0 = L.weierstrassP z - W.b₂ / 12) {z₀ : ℂ}
    (hz₀ : z₀ ∉ L.lattice) (w080711 : z₀ + z₀ ∉ L.lattice)
    (h₀ : ∃ h, φ z₀ = .some (w462664 W L z₀) (w950621 W L 1 z₀) h) :
    ∃ φ : ℂ →+ W.toAffine.Point, Function.Surjective φ ∧ (∀ z, φ z = 0 ↔ z ∈ L.lattice) ∧
      ∀ z ∉ L.lattice, ∃ h, φ z = .some (L.weierstrassP z - W.b₂ / 12)
        ((L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃) / 2) h := by
  refine ⟨φ, hsurj, w441061, fun z hz => ?_⟩
  obtain ⟨h₀, e₀⟩ := h₀
  obtain ⟨s, -, h, hs⟩ := w088846 hL w441061 hx hz
  have hy : w950621 W L s z =
      (L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃) / 2 := by
    by_cases hz2 : z + z ∈ L.lattice
    · simp [w950621, w462664, v199254 hL w441061 hx hz hz2]
    · rw [w676109 hL w441061 hx hz hz2 hz₀ w080711 hs e₀]
      simp [w950621, w462664]
  exact ⟨hy ▸ h, by rw [hs]; simp only [Point.some.injEq]; exact ⟨rfl, hy⟩⟩

theorem w495534 : w921285 := by
  intro w467323 W L hL
  obtain ⟨φ, hsurj, w441061, hx⟩ := w467323 W L hL
  obtain ⟨z₀, hz₀⟩ := (w153557 (L := L) 0).nonempty
  simp only [Set.mem_compl_iff, w544684, Set.mem_ofPred_eq, not_or] at hz₀
  obtain ⟨w922698, -, -, hz2⟩ := hz₀
  obtain ⟨s, w344415, h, hs⟩ := w088846 hL w441061 hx w922698
  rcases mul_eq_zero.1 (show (s - 1) * (s + 1) = 0 by linear_combination w344415) with e | e
  · obtain rfl : s = 1 := sub_eq_zero.1 e
    exact w188612 hL hsurj w441061 hx w922698 hz2 ⟨h, hs⟩
  · obtain rfl : s = -1 := eq_neg_of_add_eq_zero_left e
    refine w188612 hL (φ := -φ) (fun P => (hsurj (-P)).imp fun z hz => ?_) (fun z => ?_)
      (fun z hz => ?_) w922698 hz2 ?_
    · simp [hz]
    · simp [w441061]
    · rw [AddMonoidHom.neg_apply, ← hx z hz]
      rcases φ z with _ | ⟨x, y, h⟩ <;> rfl
    · have hy : W.toAffine.negY (w462664 W L z₀) (w950621 W L (-1) z₀) = w950621 W L 1 z₀ := by
        rw [w362750, neg_neg]
      refine ⟨hy ▸ (nonsingular_neg ..).mpr h, ?_⟩
      rw [AddMonoidHom.neg_apply, hs, Point.neg_some]
      simp only [hy]

end w387988.w875162.w044109
