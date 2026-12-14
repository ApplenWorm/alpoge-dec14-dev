module
public import P.M37826
public import P.M33278
public import P.M83996
public import P.M98477
public import P.M49247
public import P.M94959
public import P.M79526
public import P.M95705

@[expose] public section

namespace w387988

open WeierstrassCurve WeierstrassCurve.Affine

variable {W : WeierstrassCurve ℂ} {L : PeriodPair}

private lemma w020799 (L : PeriodPair) : (L.lattice : Set ℂ).Countable :=
  Set.countable_coe_iff.mp (Countable.of_equiv _ L.latticeEquivProd.toEquiv.symm)

private def w865761 (L : PeriodPair) (z : ℂ) : Set ℂ :=
  {t | t ∈ L.lattice ∨ z + t ∈ L.lattice ∨ z - t ∈ L.lattice}

private lemma w101298 (L : PeriodPair) (z : ℂ) :
    (w865761 L z).Countable :=
  (w020799 L).union (((w020799 L).preimage (add_right_injective z)).union
    ((w020799 L).preimage sub_right_injective))

private lemma w528036 (hF : w513139) : w315376 :=
  w000652 (w857125 hF w597493 w889080)
    (w054180 w597493
      (w857125 hF w597493 w889080))

private lemma w176590 {z : ℂ} (hz : z ∈ L.lattice) : w778996 W L z = 0 := by
  simp [w778996, hz]

section Nonsingular

variable (hW : ∀ z ∉ L.lattice, W.toAffine.Nonsingular (w204964 W L z) (w342006 W L z))
include hW

private lemma w810401 {z : ℂ} (hz : z ∉ L.lattice) :
    w778996 W L z = .some _ _ (hW z hz) := by
  simp [w778996, hz, hW z hz]

private lemma w897419 (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    w778996 W L (z + l) = w778996 W L z := by
  have hX : w204964 W L (z + l) = w204964 W L z :=
    congrArg (· - W.b₂ / 12) (L.weierstrassP_add_coe z ⟨l, hl⟩)
  have hY : w342006 W L (z + l) = w342006 W L z := by
    unfold w342006
    rw [hX]
    exact congrArg (fun u ↦ (u - W.a₁ * w204964 W L z - W.a₃) / 2)
      (L.derivWeierstrassP_add_coe z ⟨l, hl⟩)
  by_cases hz : z ∈ L.lattice
  · rw [w176590 hz, w176590 (add_mem hz hl)]
  · have w147078 : z + l ∉ L.lattice := fun h ↦ hz (by simpa using sub_mem h hl)
    rw [w810401 hW hz, w810401 hW w147078]
    simp only [Point.some.injEq]
    exact ⟨hX, hY⟩

private lemma w145004 (hF : w513139) (z : ℂ) {t : ℂ}
    (ht : t ∉ w865761 L z) :
    w778996 W L (z + t) = w778996 W L z + w778996 W L t := by
  simp only [w865761, Set.mem_ofPred_eq, not_or] at ht
  obtain ⟨ht, hs, hd⟩ := ht
  by_cases hz : z ∈ L.lattice
  · rw [add_comm z t, w897419 hW t hz, w176590 hz, zero_add]
  have hP : L.weierstrassP z ≠ L.weierstrassP t := fun h ↦
    ((hF L).2 z hz t ht h).elim hd hs
  have hX : w204964 W L z ≠ w204964 W L t := fun h ↦ hP (by simpa [w204964] using h)
  obtain ⟨hx, hy⟩ := w528036 hF W L z t hz ht hP
  rw [w810401 hW hs, w810401 hW hz, w810401 hW ht,
    Point.add_of_X_ne hX]
  simp only [Point.some.injEq]
  exact ⟨hx, hy⟩

private lemma w256951 (hF : w513139) (z w : ℂ) :
    w778996 W L (z + w) = w778996 W L z + w778996 W L w := by
  obtain ⟨t, ht⟩ : ∃ t, t ∈ (w865761 L (z + w) ∪ w865761 L w ∪
      (w + ·) ⁻¹' w865761 L z)ᶜ :=
    ((((w101298 L _).union (w101298 L w)).union
      ((w101298 L z).preimage (add_right_injective w))).dense_compl ℝ).nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, not_or] at ht
  have h := w145004 hW hF z ht.2
  rw [← add_assoc, w145004 hW hF _ ht.1.1,
    w145004 hW hF w ht.1.2, ← add_assoc] at h
  exact add_right_cancel h

end Nonsingular

private lemma w949692 (hF : w513139) (hL : w266749 W L) :
    ∀ z ∉ L.lattice, W.toAffine.Nonsingular (w204964 W L z) (w342006 W L z) :=
  (w745491 hF (w744110 hF) W L hL).1

theorem w827381 (hF : w513139) (hL : w266749 W L) (z : ℂ) :
    w778996 W L z = 0 ↔ z ∈ L.lattice := by
  refine ⟨fun h ↦ ?_, w176590⟩
  by_contra hz
  rw [w810401 (w949692 hF hL) hz] at h
  exact Point.some_ne_zero _ h

theorem w251174 (hF : w513139) (hL : w266749 W L) {z : ℂ}
    (hz : z ∉ L.lattice) : ∃ h : W.toAffine.Nonsingular (w204964 W L z) (w342006 W L z),
      w778996 W L z = .some _ _ h :=
  ⟨_, w810401 (w949692 hF hL) hz⟩

theorem w078145 (hF : w513139) (hL : w266749 W L) (z w : ℂ) :
    w778996 W L (z + w) = w778996 W L z + w778996 W L w :=
  w256951 (w949692 hF hL) hF z w

theorem w803032 (hF : w513139) (hL : w266749 W L) :
    Function.Surjective (w778996 W L) := by
  obtain ⟨hW, hsurj⟩ := w745491 hF (w744110 hF) W L hL
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨0, w176590 L.lattice.zero_mem⟩
  · obtain ⟨z, hz, hx, hy⟩ := hsurj x y h.1
    refine ⟨z, ?_⟩
    rw [w810401 hW hz]
    subst hx hy
    rfl

noncomputable def w691310 (hF : w513139) (hL : w266749 W L) :
    ℂ →+ W.toAffine.Point :=
  AddMonoidHom.mk' (w778996 W L) (w078145 hF hL)

end w387988
