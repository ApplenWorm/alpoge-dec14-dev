module
public import P.M79592
public import P.M64649
public import P.M71264

@[expose] public section

namespace w387988

private theorem w416770 (hF : w513139) (τ : ℂ →+* ℂ)
    {W : WeierstrassCurve ℂ} {L L₁ : PeriodPair} (hL : w266749 W L)
    (hL₁ : w266749 (W.map τ) L₁) {t u : ℂ} (ht : t ∉ L.lattice) (hu : u ∉ L₁.lattice)
    (h : w778996 (W.map τ) L₁ u = w535413 τ (w778996 W L t)) :
    L₁.weierstrassP u = τ (L.weierstrassP t) := by
  obtain ⟨h₁, e₁⟩ := w251174 hF hL ht
  obtain ⟨h₂, e₂⟩ := w251174 hF hL₁ hu
  rw [e₁, e₂] at h
  simp only [w535413] at h
  injection h with hx
  simp only [w204964, map_sub, map_div₀, WeierstrassCurve.map_b₂, map_ofNat] at hx
  linear_combination hx

theorem w792205 (hF : w513139) (τ : ℂ →+* ℂ)
    {W : WeierstrassCurve ℂ} {L L₁ L' : PeriodPair} {s : Finset ℂ} (hL : w266749 W L)
    (hL₁ : w266749 (W.map τ) L₁) (hs : w464293 L L' s) :
    ∃ (L'' : PeriodPair) (s'' : Finset ℂ), w464293 L₁ L'' s'' ∧
      ∃ e : s ≃ s'', ∀ t : s, L₁.weierstrassP (e t) = τ (L.weierstrassP t) ∧
        w778996 (W.map τ) L₁ (e t) = w535413 τ (w778996 W L t) := by
  obtain ⟨w734074, w866345, w265636, w143152⟩ := hs
  obtain ⟨n, hn, w000006⟩ := w633071 w734074
  let P := w691310 hF hL
  let P₁ := w691310 hF hL₁
  let Φ : W.toAffine.Point →+ (W.map τ).toAffine.Point := w639928 τ
  have hP0 : ∀ z, P z = 0 ↔ z ∈ L.lattice := w827381 hF hL
  have w854443 : ∀ z, P₁ z = 0 ↔ z ∈ L₁.lattice := w827381 hF hL₁
  have hΦ : Function.Injective Φ := w656117 τ
  let M : AddSubgroup ℂ := ((L'.lattice.toAddSubgroup.map P).map Φ).comap P₁
  have w812930 : ∀ z, z ∈ M ↔ ∃ y ∈ L'.lattice, Φ (P y) = P₁ z := by
    intro z
    simp only [M, AddSubgroup.mem_comap, AddSubgroup.mem_map, Submodule.mem_toAddSubgroup]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, h⟩
      exact ⟨y, hy, h⟩
    · rintro ⟨y, hy, h⟩
      exact ⟨_, ⟨y, hy, rfl⟩, h⟩
  have w944725 : ∀ x ∈ L₁.lattice, x ∈ M := fun x hx =>
    (w812930 x).2 ⟨0, zero_mem _, by rw [map_zero, map_zero, (w854443 x).2 hx]⟩
  have hM : ∀ x ∈ M, (n : ℂ) * x ∈ L₁.lattice := by
    intro x hx
    obtain ⟨y, hy, h⟩ := (w812930 x).1 hx
    rw [← w854443, ← nsmul_eq_mul, map_nsmul, ← h, ← map_nsmul, ← map_nsmul, nsmul_eq_mul,
      (hP0 _).2 (w000006 y hy), map_zero]
  obtain ⟨L'', w382636⟩ := w595064 L₁ M hn w944725 hM
  choose e he using fun t : ℂ =>
    w803032 hF hL₁ (w535413 τ (w778996 W L t))
  have w681963 : ∀ t, P₁ (e t) = Φ (P t) := he
  have w036682 : ∀ t t', P₁ (e t) = P₁ (e t') → t - t' ∈ L.lattice := by
    intro t t' h
    rw [w681963, w681963] at h
    rw [← hP0, map_sub, hΦ h, sub_self]
  have hnot : ∀ t ∈ s, e t ∉ L₁.lattice := by
    intro t ht h
    apply (w866345 t ht).2
    rw [← hP0]
    apply hΦ
    rw [map_zero, ← w681963, (w854443 _).2 h]
  have w442668 : ∀ t ∈ s, ∀ t' ∈ s, e t = e t' → t = t' := fun t ht t' ht' h =>
    w265636 t ht t' ht' (w036682 t t' (by rw [h]))
  refine ⟨L'', s.image e, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun x hx => (w382636 x).2 (w944725 x hx)
  · simp only [Finset.mem_image]
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨(w382636 _).2 ((w812930 _).2 ⟨t, (w866345 t ht).1, (w681963 t).symm⟩), hnot t ht⟩
  · simp only [Finset.mem_image]
    rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ h
    rw [w265636 t ht t' ht' (w036682 t t' ?_)]
    rw [← sub_eq_zero, ← map_sub, (w854443 _).2 h]
  · intro z hz
    obtain ⟨y, hy, h⟩ := (w812930 z).1 ((w382636 z).1 hz)
    rcases w143152 y hy with hyL | ⟨t, ht, w500833⟩
    · left
      rw [← w854443, ← h, (hP0 y).2 hyL, map_zero]
    · right
      refine ⟨e t, Finset.mem_image_of_mem e ht, ?_⟩
      rw [← w854443, map_sub, ← h, w681963, ← map_sub, ← map_sub, (hP0 _).2 w500833, map_zero]
  · refine ⟨Equiv.ofBijective (fun t : s => ⟨e t, Finset.mem_image_of_mem e t.2⟩) ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨t, ht⟩ ⟨t', ht'⟩ h
      exact Subtype.ext (w442668 t ht t' ht' (congrArg Subtype.val h))
    · rintro ⟨_, h⟩
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h
      exact ⟨⟨t, ht⟩, rfl⟩
    · rintro ⟨t, ht⟩
      exact ⟨w416770 hF τ hL hL₁ (w866345 t ht).2 (hnot t ht) (he t),
        he t⟩

end w387988
