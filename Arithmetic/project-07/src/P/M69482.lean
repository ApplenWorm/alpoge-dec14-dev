module
public import P.M49523
public import P.M35431
public import P.M77296
public import P.M78374

@[expose] public section

namespace w387988

open WeierstrassCurve WeierstrassCurve.Affine

private lemma w632875 (hF : w513139) {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : w266749 W L) (z w : ℂ) :
    w778996 W L (z - w) = w778996 W L z - w778996 W L w :=
  map_sub (w691310 hF hL) z w

private lemma w535408 (τ : ℂ ≃+* ℂ) {W : WeierstrassCurve ℂ}
    (hτ : W.map (τ : ℂ →+* ℂ) = W) (L : PeriodPair) (u v : ℂ) :
    w204964 W L u = τ (w204964 W L v) ∧ w342006 W L u = τ (w342006 W L v) ↔
      L.weierstrassP u = τ (L.weierstrassP v) ∧
        L.derivWeierstrassP u = τ (L.derivWeierstrassP v) := by
  have hb₂ : τ W.b₂ = W.b₂ := by
    have h := congrArg WeierstrassCurve.b₂ hτ
    rwa [WeierstrassCurve.map_b₂] at h
  have ha₁ : τ W.a₁ = W.a₁ := congrArg WeierstrassCurve.a₁ hτ
  have ha₃ : τ W.a₃ = W.a₃ := congrArg WeierstrassCurve.a₃ hτ
  simp only [w342006, w204964, map_sub, map_div₀, map_mul, map_ofNat, hb₂, ha₁, ha₃]
  constructor
  · rintro ⟨hx, hy⟩
    have hP : L.weierstrassP u = τ (L.weierstrassP v) := by linear_combination hx
    exact ⟨hP, by linear_combination 2 * hy + W.a₁ * hP⟩
  · rintro ⟨hP, hD⟩
    rw [hP, hD]
    exact ⟨rfl, rfl⟩

private lemma w565693 (hF : w513139) (τ : ℂ ≃+* ℂ)
    {W : WeierstrassCurve ℂ} (hτ : W.map (τ : ℂ →+* ℂ) = W) {L : PeriodPair}
    (hL : w266749 W L) {u v : ℂ} (w573381 : v ∉ L.lattice)
    (h : w778996 W L u = w565881 (τ : ℂ →+* ℂ) hτ (w778996 W L v)) :
    u ∉ L.lattice ∧ L.weierstrassP u = τ (L.weierstrassP v) ∧
      L.derivWeierstrassP u = τ (L.derivWeierstrassP v) := by
  obtain ⟨h₁, e₁⟩ := w251174 hF hL w573381
  obtain ⟨h₁', e₁'⟩ := w038762 (τ : ℂ →+* ℂ) hτ h₁
  rw [e₁, e₁'] at h
  have hu : u ∉ L.lattice := fun hu ↦ by
    rw [(w827381 hF hL u).2 hu] at h
    exact Point.some_ne_zero _ h.symm
  obtain ⟨h₂, e₂⟩ := w251174 hF hL hu
  rw [e₂, Point.some.injEq] at h
  exact ⟨hu, (w535408 τ hτ L u v).1 h⟩

private lemma w887752 (hF : w513139) (τ : ℂ ≃+* ℂ)
    {W : WeierstrassCurve ℂ} (hτ : W.map (τ : ℂ →+* ℂ) = W) {L : PeriodPair}
    (hL : w266749 W L) {u v : ℂ} (hu : u ∉ L.lattice) (w573381 : v ∉ L.lattice)
    (hP : L.weierstrassP u = τ (L.weierstrassP v))
    (hD : L.derivWeierstrassP u = τ (L.derivWeierstrassP v)) :
    w778996 W L u = w565881 (τ : ℂ →+* ℂ) hτ (w778996 W L v) := by
  obtain ⟨h₁, e₁⟩ := w251174 hF hL w573381
  obtain ⟨h₁', e₁'⟩ := w038762 (τ : ℂ →+* ℂ) hτ h₁
  obtain ⟨h₂, e₂⟩ := w251174 hF hL hu
  rw [e₁, e₁', e₂, Point.some.injEq]
  exact (w535408 τ hτ L u v).2 ⟨hP, hD⟩

theorem w804088 (hF : w513139) {W₁ W₂ : WeierstrassCurve ℂ}
    (τ : ℂ ≃+* ℂ) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁) (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂)
    {L₁ L₂ : PeriodPair} (hL₁ : w266749 W₁ L₁) (hL₂ : w266749 W₂ L₂) {β : ℂ}
    (hβ : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice) {Ψ w306442 : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (hΨ : ∀ z, Ψ (w778996 W₁ L₁ z) = w778996 W₂ L₂ (β * z))
    (w795795 : ∀ z, w306442 (w778996 W₁ L₁ z) = w778996 W₂ L₂ (τ β * z))
    (P : W₁.toAffine.Point) :
    w565881 (τ : ℂ →+* ℂ) hτ₂ (Ψ P) = w306442 (w565881 (τ : ℂ →+* ℂ) hτ₁ P) := by
  have h0 : ∀ {W : WeierstrassCurve ℂ} {L : PeriodPair}, w266749 W L →
      ∀ w ∈ L.lattice, w778996 W L w = 0 := fun hL w hw ↦
    (w827381 hF hL w).2 hw
  obtain ⟨z, rfl⟩ := w803032 hF hL₁ P
  obtain ⟨z', w583515⟩ := w803032 hF hL₁
    (w565881 (τ : ℂ →+* ℂ) hτ₁ (w778996 W₁ L₁ z))
  rw [← w583515, hΨ, w795795]
  rcases eq_or_ne β 0 with rfl | w814361
  · rw [map_zero, zero_mul, zero_mul, h0 hL₂ 0 (zero_mem _), map_zero]
  obtain ⟨L', hL', -⟩ := w577245 L₂ w814361
  obtain ⟨s, hs⟩ := w444162 (L := L₁) (L' := L') fun ω hω ↦ (hL' ω).mpr (hβ ω hω)
  obtain ⟨L'', s'', w382636, hs'', e, he⟩ := w356533 τ hF hτ₁ hτ₂ hL₁ hL₂ w814361 hL' hs
  have hinj := w616696 (τ : ℂ →+* ℂ) hτ₁
  have hsub : ∀ t : s, w778996 W₁ L₁ (z' - e t) =
      w565881 (τ : ℂ →+* ℂ) hτ₁ (w778996 W₁ L₁ (z - t)) := fun t ↦ by
    rw [w632875 hF hL₁, w632875 hF hL₁, map_sub, w583515, he]
  have w441061 : z ∈ L'.lattice ↔ z' ∈ L''.lattice := by
    constructor
    · intro hz
      rcases hs.2.2.2 z hz with w922698 | ⟨t, ht, hzt⟩
      · have h1 : w778996 W₁ L₁ z' = 0 := by rw [w583515, h0 hL₁ z w922698, map_zero]
        exact hs''.1 ((w827381 hF             hL₁ z').1 h1)
      · have h1 : w778996 W₁ L₁ (z' - e ⟨t, ht⟩) = 0 := by
          rw [hsub, h0 hL₁ _ hzt, map_zero]
        have h2 := hs''.1 ((w827381 hF hL₁ _).1 h1)
        simpa using add_mem h2 (hs''.2.1 _ (e ⟨t, ht⟩).2).1
    · intro hz
      rcases hs''.2.2.2 z' hz with w922698 | ⟨t'', ht'', hzt⟩
      · have h1 : w778996 W₁ L₁ z = 0 := hinj (by rw [← w583515, h0 hL₁ _ w922698, map_zero])
        exact hs.1 ((w827381 hF hL₁ z).1 h1)
      · obtain ⟨t, ht⟩ : ∃ t : s, e t = ⟨t'', ht''⟩ := e.surjective _
        have h1 : w778996 W₁ L₁ (z - t) = 0 := by
          apply hinj
          rw [← hsub, map_zero, ht]
          exact h0 hL₁ _ hzt
        have h2 := hs.1 ((w827381 hF hL₁ _).1 h1)
        simpa using add_mem h2 (hs.2.1 _ t.2).1
  by_cases hz : z ∈ L'.lattice
  · rw [h0 hL₂ _ ((hL' z).1 hz), h0 hL₂ _ ((w382636 z').1 (w441061.1 hz)), map_zero]
  have w922698 : z ∉ L₁.lattice := fun h ↦ hz (hs.1 h)
  have hzt : ∀ t : s, z - t ∉ L₁.lattice := fun t h ↦
    hz (by simpa using add_mem (hs.1 h) (hs.2.1 _ t.2).1)
  obtain ⟨-, hP0, hD0⟩ := w565693 hF τ hτ₁ hL₁ w922698 w583515
  have w462405 : ∀ t : s, L₁.weierstrassP (z' - e t) = τ (L₁.weierstrassP (z - t)) := fun t ↦
    (w565693 hF τ hτ₁ hL₁ (hzt t) (hsub t)).2.1
  have w378312 : ∀ t : s, L₁.derivWeierstrassP (z' - e t) = τ (L₁.derivWeierstrassP (z - t)) :=
    fun t ↦ (w565693 hF τ hτ₁ hL₁ (hzt t) (hsub t)).2.2
  have hPe : ∀ t : s, L₁.weierstrassP (e t) = τ (L₁.weierstrassP t) := fun t ↦
    (w565693 hF τ hτ₁ hL₁ (hs.2.1 _ t.2).2 (he t)).2.1
  obtain ⟨A₁, A₂⟩ := w234534 w814361 hL' hs z
  obtain ⟨B₁, B₂⟩ := w234534 ((map_ne_zero τ).2 w814361) w382636 hs'' z'
  refine (w887752 hF τ hτ₂ hL₂ (fun h ↦ w441061.not.mp hz
    ((w382636 z').2 h)) (fun h ↦ hz ((hL' z).2 h)) ?_ ?_).symm
  · rw [B₁, A₁, ← Finset.sum_coe_sort s'', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [map_mul, map_pow, map_inv₀, map_add, map_sum, map_sub, hP0, w462405, hPe]
  · rw [B₂, A₂, ← Finset.sum_coe_sort s'', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [map_mul, map_pow, map_inv₀, map_add, map_sum, hD0, w378312]

end w387988
