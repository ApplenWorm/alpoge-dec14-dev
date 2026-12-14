module
public import P.M14613
public import P.M61247
public import P.M58944
public import P.M35431
public import P.M78374
public import P.M50243
public import P.M15992

@[expose] public section

namespace w387988.v622112

open WeierstrassCurve WeierstrassCurve.Affine

private lemma w655426 {P Q : PeriodPair} (h : P.lattice = Q.lattice) (n : ℕ) :
    P.G n = Q.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

private lemma w820858 {τ : ℂ →+* ℂ} {W : WeierstrassCurve ℂ} {L M : PeriodPair}
    (hL : w266749 W L) (hM : w266749 (W.map τ) M) :
    M.g₂ = τ L.g₂ ∧ M.g₃ = τ L.g₃ := by
  rw [hM.1, hM.2, hL.1, hL.2, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, map_div₀, map_div₀,
    map_ofNat, map_ofNat]
  exact ⟨rfl, rfl⟩

private lemma w970682 (τ : ℂ →+* ℂ) {L L' M M' : PeriodPair}
    {s s'' : Finset ℂ} (hs : w464293 L L' s) (hs'' : w464293 M M' s'') (e : s ≃ s'')
    (he : ∀ t : s, M.weierstrassP (e t) = τ (L.weierstrassP t)) (h₂ : M.g₂ = τ L.g₂)
    (h₃ : M.g₃ = τ L.g₃) : M'.g₂ = τ L'.g₂ ∧ M'.g₃ = τ L'.g₃ := by
  constructor
  · rw [w110336 hs'', w110336 hs, ← Finset.sum_coe_sort s'',
      ← e.sum_comp, ← Finset.sum_coe_sort s, map_add, map_sum]
    simp only [he, h₂, map_sub, map_mul, map_pow, map_ofNat]
  · rw [w143140 hs'', w143140 hs, ← Finset.sum_coe_sort s'',
      ← e.sum_comp, ← Finset.sum_coe_sort s, map_add, map_sum]
    simp only [he, h₂, h₃, map_sub, map_mul, map_pow, map_ofNat]

private lemma w829604 (hF : w513139) (τ : ℂ ≃+* ℂ)
    {W₁ W₂ : WeierstrassCurve ℂ} {L₁ L₂ M₁ M₂ L' : PeriodPair} (hL₁ : w266749 W₁ L₁)
    (hL₂ : w266749 W₂ L₂) (hM₁ : w266749 (W₁.map (τ : ℂ →+* ℂ)) M₁)
    (hM₂ : w266749 (W₂.map (τ : ℂ →+* ℂ)) M₂) {β : ℂ} (hβ : β ≠ 0)
    (hL' : ∀ z, z ∈ L'.lattice ↔ β * z ∈ L₂.lattice) {s : Finset ℂ} (hs : w464293 L₁ L' s) :
    ∃ (L'' : PeriodPair) (s'' : Finset ℂ), (∀ z, z ∈ L''.lattice ↔ τ β * z ∈ M₂.lattice) ∧
      w464293 M₁ L'' s'' ∧ ∃ e : s ≃ s'', ∀ t : s,
        M₁.weierstrassP (e t) = τ (L₁.weierstrassP t) ∧
          w778996 (W₁.map (τ : ℂ →+* ℂ)) M₁ (e t) =
            w535413 (τ : ℂ →+* ℂ) (w778996 W₁ L₁ t) := by
  obtain ⟨L'', s'', hs'', e, he⟩ := w792205 hF (τ : ℂ →+* ℂ) hL₁ hM₁ hs
  obtain ⟨hg₂, hg₃⟩ := w820858 hL₁ hM₁
  obtain ⟨hm₂, w881370⟩ := w820858 hL₂ hM₂
  obtain ⟨h₂, h₃⟩ := w970682 (τ : ℂ →+* ℂ) hs hs'' e (fun t ↦ (he t).1) hg₂ hg₃
  obtain ⟨L₀, w706792, w526101, w946765, -⟩ := w577245 L₂ hβ
  have w119982 : L'.lattice = L₀.lattice := by
    ext z
    rw [hL', w706792]
  have w607208 : τ β ≠ 0 := (map_ne_zero τ).mpr hβ
  obtain ⟨L₃, w074652, w358239, w377765, -⟩ := w577245 M₂ w607208
  have w931981 : L''.lattice = L₃.lattice := by
    have w910414 : L'.g₂ = L₀.g₂ := by rw [PeriodPair.g₂, PeriodPair.g₂, w655426 w119982]
    have w783983 : L'.g₃ = L₀.g₃ := by rw [PeriodPair.g₃, PeriodPair.g₃, w655426 w119982]
    refine w006740 ?_ ?_
    · rw [h₂, w910414, w526101, w358239, hm₂, map_mul, map_pow]
      rfl
    · rw [h₃, w783983, w946765, w377765, w881370, map_mul, map_pow]
      rfl
  exact ⟨L'', s'', fun z ↦ by rw [w931981, w074652], hs'', e, he⟩

private lemma w189273 (τ : ℂ →+* ℂ) (W : WeierstrassCurve ℂ) (L M : PeriodPair)
    (u v : ℂ) :
    w204964 (W.map τ) M u = τ (w204964 W L v) ∧ w342006 (W.map τ) M u = τ (w342006 W L v) ↔
      M.weierstrassP u = τ (L.weierstrassP v) ∧
        M.derivWeierstrassP u = τ (L.derivWeierstrassP v) := by
  simp only [w342006, w204964, map_sub, map_div₀, map_mul, map_ofNat, WeierstrassCurve.map_b₂,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃]
  constructor
  · rintro ⟨hx, hy⟩
    have hP : M.weierstrassP u = τ (L.weierstrassP v) := by linear_combination hx
    exact ⟨hP, by linear_combination 2 * hy + τ W.a₁ * hP⟩
  · rintro ⟨hP, hD⟩
    rw [hP, hD]
    exact ⟨rfl, rfl⟩

private lemma w860923 (hF : w513139) (τ : ℂ →+* ℂ)
    {W : WeierstrassCurve ℂ} {L M : PeriodPair} (hL : w266749 W L)
    (hM : w266749 (W.map τ) M) {u v : ℂ} (w573381 : v ∉ L.lattice)
    (h : w778996 (W.map τ) M u = w535413 τ (w778996 W L v)) :
    u ∉ M.lattice ∧ M.weierstrassP u = τ (L.weierstrassP v) ∧
      M.derivWeierstrassP u = τ (L.derivWeierstrassP v) := by
  obtain ⟨h₁, e₁⟩ := w251174 hF hL w573381
  rw [e₁] at h
  simp only [w535413] at h
  have hu : u ∉ M.lattice := fun hu ↦ by
    rw [(w827381 hF hM u).2 hu] at h
    exact Point.some_ne_zero _ h.symm
  obtain ⟨h₂, e₂⟩ := w251174 hF hM hu
  rw [e₂, Point.some.injEq] at h
  exact ⟨hu, (w189273 τ W L M u v).1 h⟩

private lemma w073536 (hF : w513139) (τ : ℂ →+* ℂ)
    {W : WeierstrassCurve ℂ} {L M : PeriodPair} (hL : w266749 W L)
    (hM : w266749 (W.map τ) M) {u v : ℂ} (hu : u ∉ M.lattice) (w573381 : v ∉ L.lattice)
    (hP : M.weierstrassP u = τ (L.weierstrassP v))
    (hD : M.derivWeierstrassP u = τ (L.derivWeierstrassP v)) :
    w778996 (W.map τ) M u = w535413 τ (w778996 W L v) := by
  obtain ⟨h₁, e₁⟩ := w251174 hF hL w573381
  obtain ⟨h₂, e₂⟩ := w251174 hF hM hu
  rw [e₁, e₂]
  simp only [w535413, Point.some.injEq]
  exact (w189273 τ W L M u v).2 ⟨hP, hD⟩

theorem w992122 (hF : w513139) (τ : ℂ ≃+* ℂ)
    {W₁ W₂ W₁' W₂' : WeierstrassCurve ℂ} (h₁ : W₁.map (τ : ℂ →+* ℂ) = W₁')
    (h₂ : W₂.map (τ : ℂ →+* ℂ) = W₂') {L₁ L₂ M₁ M₂ : PeriodPair} (hL₁ : w266749 W₁ L₁)
    (hL₂ : w266749 W₂ L₂) (hM₁ : w266749 W₁' M₁) (hM₂ : w266749 W₂' M₂)
    {β : ℂ} (w814361 : β ≠ 0) (hβ : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice) :
    (∀ ω ∈ M₁.lattice, τ β * ω ∈ M₂.lattice) ∧
      ∀ (Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point) (w306442 : W₁'.toAffine.Point →+ W₂'.toAffine.Point),
        (∀ z, Ψ (w778996 W₁ L₁ z) = w778996 W₂ L₂ (β * z)) →
        (∀ z, w306442 (w778996 W₁' M₁ z) = w778996 W₂' M₂ (τ β * z)) →
        ∀ P, w565881 (τ : ℂ →+* ℂ) h₂ (Ψ P) = w306442 (w565881 (τ : ℂ →+* ℂ) h₁ P) := by
  subst h₁ h₂
  obtain ⟨L', hL', -⟩ := w577245 L₂ w814361
  obtain ⟨s, hs⟩ := w444162 (L := L₁) (L' := L') fun ω hω ↦ (hL' ω).mpr (hβ ω hω)
  obtain ⟨L'', s'', w382636, hs'', e, he⟩ :=
    w829604 hF τ hL₁ hL₂ hM₁ hM₂ w814361 hL' hs
  refine ⟨fun ω hω ↦ (w382636 ω).mp (hs''.1 hω), fun Ψ w306442 hΨ w795795 P ↦ ?_⟩
  change w535413 (τ : ℂ →+* ℂ) (Ψ P) = w306442 (w535413 (τ : ℂ →+* ℂ) P)
  have w607208 : τ β ≠ 0 := (map_ne_zero τ).2 w814361
  have h0 : ∀ {W : WeierstrassCurve ℂ} {L : PeriodPair}, w266749 W L →
      ∀ w ∈ L.lattice, w778996 W L w = 0 := fun hL w hw ↦
    (w827381 hF hL w).2 hw
  have hsub : ∀ {W : WeierstrassCurve ℂ} {L : PeriodPair}, w266749 W L → ∀ z w,
      w778996 W L (z - w) = w778996 W L z - w778996 W L w := fun hL z w ↦
    map_sub (w691310 hF hL) z w
  have w136866 : ∀ {W : WeierstrassCurve ℂ},
      w535413 (τ : ℂ →+* ℂ) (0 : W.toAffine.Point) = 0 := fun {_} ↦ rfl
  have w428092 : ∀ P Q : W₁.toAffine.Point, w535413 (τ : ℂ →+* ℂ) (P - Q) =
      w535413 (τ : ℂ →+* ℂ) P - w535413 (τ : ℂ →+* ℂ) Q :=
    map_sub (w639928 (τ : ℂ →+* ℂ))
  have hinj := w656117 (τ : ℂ →+* ℂ) (W := W₁)
  obtain ⟨z, rfl⟩ := w803032 hF hL₁ P
  obtain ⟨z', w583515⟩ := w803032 hF hM₁
    (w535413 (τ : ℂ →+* ℂ) (w778996 W₁ L₁ z))
  rw [← w583515, hΨ, w795795]
  have w117265 : ∀ t : s, w778996 (W₁.map (τ : ℂ →+* ℂ)) M₁ (z' - e t) =
      w535413 (τ : ℂ →+* ℂ) (w778996 W₁ L₁ (z - t)) := fun t ↦ by
    rw [hsub hM₁, hsub hL₁, w428092, w583515, (he t).2]
  have w441061 : z ∈ L'.lattice ↔ z' ∈ L''.lattice := by
    constructor
    · intro hz
      rcases hs.2.2.2 z hz with w922698 | ⟨t, ht, hzt⟩
      · have h1 : w778996 (W₁.map (τ : ℂ →+* ℂ)) M₁ z' = 0 := by
          rw [w583515, h0 hL₁ z w922698, w136866]
        exact hs''.1 ((w827381 hF hM₁ z').1 h1)
      · have h1 : w778996 (W₁.map (τ : ℂ →+* ℂ)) M₁ (z' - e ⟨t, ht⟩) = 0 := by
          rw [w117265, h0 hL₁ _ hzt, w136866]
        have h2 := hs''.1 ((w827381 hF hM₁ _).1 h1)
        simpa using add_mem h2 (hs''.2.1 _ (e ⟨t, ht⟩).2).1
    · intro hz
      rcases hs''.2.2.2 z' hz with w922698 | ⟨t'', ht'', hzt⟩
      · have h1 : w778996 W₁ L₁ z = 0 := hinj (by rw [← w583515, h0 hM₁ _ w922698, w136866])
        exact hs.1 ((w827381 hF hL₁ z).1 h1)
      · obtain ⟨t, ht⟩ : ∃ t : s, e t = ⟨t'', ht''⟩ := e.surjective _
        have h1 : w778996 W₁ L₁ (z - t) = 0 := by
          apply hinj
          rw [← w117265, ht, w136866]
          exact h0 hM₁ _ hzt
        have h2 := hs.1 ((w827381 hF hL₁ _).1 h1)
        simpa using add_mem h2 (hs.2.1 _ t.2).1
  by_cases hz : z ∈ L'.lattice
  · rw [h0 hL₂ _ ((hL' z).1 hz), h0 hM₂ _ ((w382636 z').1 (w441061.1 hz)), w136866]
  have w922698 : z ∉ L₁.lattice := fun h ↦ hz (hs.1 h)
  have hzt : ∀ t : s, z - t ∉ L₁.lattice := fun t h ↦
    hz (by simpa using add_mem (hs.1 h) (hs.2.1 _ t.2).1)
  obtain ⟨-, hP0, hD0⟩ := w860923 hF _ hL₁ hM₁ w922698 w583515
  have w462405 : ∀ t : s, M₁.weierstrassP (z' - e t) = τ (L₁.weierstrassP (z - t)) := fun t ↦
    (w860923 hF _ hL₁ hM₁ (hzt t) (w117265 t)).2.1
  have w378312 : ∀ t : s, M₁.derivWeierstrassP (z' - e t) = τ (L₁.derivWeierstrassP (z - t)) :=
    fun t ↦ (w860923 hF _ hL₁ hM₁ (hzt t) (w117265 t)).2.2
  have hPe : ∀ t : s, M₁.weierstrassP (e t) = τ (L₁.weierstrassP t) := fun t ↦ (he t).1
  obtain ⟨A₁, A₂⟩ := w234534 w814361 hL' hs z
  obtain ⟨B₁, B₂⟩ := w234534 w607208 w382636 hs'' z'
  refine (w073536 hF _ hL₂ hM₂ (fun h ↦ w441061.not.mp hz
    ((w382636 z').2 h)) (fun h ↦ hz ((hL' z).2 h)) ?_ ?_).symm
  · rw [B₁, A₁, ← Finset.sum_coe_sort s'', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [RingHom.coe_coe, map_mul, map_pow, map_inv₀, map_add, map_sum, map_sub, hP0, w462405,
      hPe]
  · rw [B₂, A₂, ← Finset.sum_coe_sort s'', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [RingHom.coe_coe, map_mul, map_pow, map_inv₀, map_add, map_sum, hD0, w378312]

end w387988.v622112
