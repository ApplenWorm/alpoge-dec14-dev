module

public import P.M78254

@[expose] public section

namespace w387988

open WeierstrassCurve WeierstrassCurve.Affine

variable {W : WeierstrassCurve ℂ} {L : PeriodPair}

open scoped Classical in
private noncomputable def w778996
    (hW : ∀ z ∉ L.lattice, W.toAffine.Nonsingular (w204964 W L z) (w342006 W L z)) (z : ℂ) :
    W.toAffine.Point :=
  if hz : z ∈ L.lattice then 0 else .some _ _ (hW z hz)

private def w865761 (L : PeriodPair) (z : ℂ) : Set ℂ :=
  {t | t ∈ L.lattice ∨ z + t ∈ L.lattice ∨ z - t ∈ L.lattice}

private lemma w020799 (L : PeriodPair) : (L.lattice : Set ℂ).Countable :=
  Set.countable_coe_iff.mp (Countable.of_equiv _ L.latticeEquivProd.toEquiv.symm)

private lemma w101298 (L : PeriodPair) (z : ℂ) :
    (w865761 L z).Countable :=
  (w020799 L).union (((w020799 L).preimage (add_right_injective z)).union
    ((w020799 L).preimage sub_right_injective))

variable (hW : ∀ z ∉ L.lattice, W.toAffine.Nonsingular (w204964 W L z) (w342006 W L z))

private lemma w176590 {z : ℂ} (hz : z ∈ L.lattice) : w778996 hW z = 0 := by
  simp [w778996, hz]

private lemma w897419 (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    w778996 hW (z + l) = w778996 hW z := by
  have hX : w204964 W L (z + l) = w204964 W L z :=
    congrArg (· - W.b₂ / 12) (L.weierstrassP_add_coe z ⟨l, hl⟩)
  have hY : w342006 W L (z + l) = w342006 W L z := by
    unfold w342006
    rw [hX]
    exact congrArg (fun u ↦ (u - W.a₁ * w204964 W L z - W.a₃) / 2)
      (L.derivWeierstrassP_add_coe z ⟨l, hl⟩)
  by_cases hz : z ∈ L.lattice
  · rw [w176590 hW hz, w176590 hW (add_mem hz hl)]
  · have w147078 : z + l ∉ L.lattice := fun h ↦ hz (by simpa using sub_mem h hl)
    simp only [w778996, hz, w147078, dite_false, Point.some.injEq]
    exact ⟨hX, hY⟩

private lemma w078145 (hF : w513139) (w436837 : w315376) (z : ℂ) {t : ℂ}
    (ht : t ∉ w865761 L z) :
    w778996 hW (z + t) = w778996 hW z + w778996 hW t := by
  simp only [w865761, Set.mem_ofPred_eq, not_or] at ht
  obtain ⟨ht, hs, hd⟩ := ht
  by_cases hz : z ∈ L.lattice
  · rw [add_comm z t, w897419 hW t hz, w176590 hW hz, zero_add]
  have hP : L.weierstrassP z ≠ L.weierstrassP t := fun h ↦
    ((hF L).2 z hz t ht h).elim hd hs
  have hX : w204964 W L z ≠ w204964 W L t := fun h ↦ hP (by simpa [w204964] using h)
  obtain ⟨hx, hy⟩ := w436837 W L z t hz ht hP
  simp only [w778996, hz, ht, hs, dite_false, Point.add_of_X_ne hX, Point.some.injEq]
  exact ⟨hx, hy⟩

private lemma w296778 (hF : w513139) (w436837 : w315376) (z w : ℂ) :
    w778996 hW (z + w) = w778996 hW z + w778996 hW w := by
  obtain ⟨t, ht⟩ : ∃ t, t ∈ (w865761 L (z + w) ∪ w865761 L w ∪
      (w + ·) ⁻¹' w865761 L z)ᶜ :=
    ((((w101298 L _).union (w101298 L w)).union
      ((w101298 L z).preimage (add_right_injective w))).dense_compl ℝ).nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, not_or] at ht
  have h := w078145 hW hF w436837 z ht.2
  rw [← add_assoc, w078145 hW hF w436837 _ ht.1.1, w078145 hW hF w436837 w ht.1.2,
    ← add_assoc] at h
  exact add_right_cancel h

theorem w298751 : w352365 := by
  intro hF hC w436837 W L hL
  obtain ⟨hW, hsurj⟩ := hC W L hL
  refine ⟨AddMonoidHom.mk' (w778996 hW) (w296778 hW hF w436837), ?_, ?_, ?_⟩
  · rintro (_ | ⟨x, y, h⟩)
    · exact ⟨0, w176590 hW L.lattice.zero_mem⟩
    · obtain ⟨z, hz, hx, hy⟩ := hsurj x y h.1
      refine ⟨z, ?_⟩
      simp only [AddMonoidHom.mk'_apply, w778996, hz, dite_false, Point.some.injEq]
      exact ⟨hx, hy⟩
  · intro z
    by_cases hz : z ∈ L.lattice
    · simp [w176590 hW hz, hz]
    · simp [w778996, hz, Point.some_ne_zero]
  · intro z hz
    simp [w778996, hz, Point.xRep_some, w204964]

end w387988
