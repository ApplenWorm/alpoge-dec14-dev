import P.M31198

open scoped LaurentSeries
open MvPolynomial

namespace w439130.w705092.w541206.w911996
open v476208 Cone

variable {g : ℕ}

private lemma w165284 (L : Type) [Field L] [CharZero L] (g : ℕ) : IsUnit (small g : L) :=
  IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private lemma w142340 {L : Type} [Field L] {O : ValuationSubring L}
    (h : O.valuation (small g : L) = 1) : IsUnit (small g : O) :=
  (O.valuation_eq_one_iff _).2 (by simpa using h)

private lemma w112020 {L : Type} [Field L] [CharZero L] {O : ValuationSubring L}
    (h : ∀ c : ℚ, (c : L) ∈ O) : IsUnit (small g : O) := by
  have w713276 : (small g : L) ≠ 0 := (w165284 L g).ne_zero
  refine isUnit_iff_exists_inv.2 ⟨⟨(small g : L)⁻¹, by simpa using h (small g : ℚ)⁻¹⟩, Subtype.ext ?_⟩
  simp [w713276]

private lemma w613096 {R R' : Type} [CommRing R] [CommRing R'] (C : w569116 R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) :=
  rfl

private lemma w948036 {R : Type} [CommRing R] {C C' : w569116 R g} (hg : C.w658876 = C'.w658876)
    (hc : ∀ j w, C.c j w = C'.c j w) : C = C' := by
  cases C
  cases C'
  simp only at hg
  subst hg
  congr
  funext j
  ext n
  simpa [w569116.c] using hc j (n + j)

private lemma v439727 {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    {C C' : w569116 R g} (h : C.map ρ = C'.map ρ) : C = C' := by
  have hg : C.w658876 = C'.w658876 := by simpa [w569116.map] using congrArg w569116.w658876 h
  exact w948036 hg fun j w => hρ (by rw [← w613096, ← w613096, h])

private lemma w891540 (cells : v174840) {R : Type} [CommRing R] (C : w569116 R g) : C.v463352 C 1 AlgEquiv.refl :=
  ⟨(cells.w930249.w700253 R).1, by rw [AlgEquiv.refl_toAlgHom, Subalgebra.map_id]⟩

private lemma w870819 (cells : v174840) {L : Type} [Field L] [CharZero L] {C : w569116 L g} {S : Finset ℕ}
    (hg : 0 < g) (hC : C.w232148 S) : C.w869807 S 0 C := by
  obtain ⟨hV, hE, hN, hS⟩ := hC
  refine ⟨⟨fun _ _ => rfl, hV, hS, AlgEquiv.refl, w891540 cells C, ?_⟩, hN, ?_⟩
  · simp only [w569116.v688623, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    exact hN.1
  · exact (cells.normalForm L g C hg (w165284 L g) hV hE).1

private lemma w966636 (cells : v174840) {R : Type} [CommRing R] {C D D' : w569116 R g} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h : C.v463352 D 1 Φ) (h' : C.v463352 D' 1 Ψ) : D.v463352 D' 1 (Φ.symm.trans Ψ) := by
  have hc := ((cells.w930249.w700253 R).2 1).2 Φ h.1
  have hc' := ((cells.w930249.w700253 R).2 1⁻¹).2 Φ.symm hc.1
  refine ⟨by simpa using hc'.2.1 1 Ψ h'.1, ?_⟩
  rw [← h.2, ← h'.2, Subalgebra.map_map]
  congr 1
  ext y
  simp

private lemma w193457 (cells : v174840) (w528839 : w110070) {L : Type} [Field L] {D : w569116 L g} (hg : 0 < g)
    (hD : D.v225906) (hδ : D.w184541 fun _ : Unit => 1) : ¬ D.w839332 := fun hb =>
  (w528839 L g D D hg hD).2.2 hδ L (RingHom.id L) ((cells.w634955 L g D hg hD).2.2.2 L (RingHom.id L) hb)

private lemma w414028 (maximal : v150027) (w528839 : w110070) {L : Type} [Field L]
    {O : ValuationSubring L} (hg : 0 < g) (hs : IsUnit (small g : O)) {D₀ : w569116 O g} {D' : w569116 L g}
    {Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩} (h₀ : D₀.v225906) (hδ : D₀.w184541 fun _ : Unit => 1) (hV : D'.v225906) (hN : D'.v645707)
    (hiso : (D₀.map O.subtype).v463352 D' 1 Φ) : ∃ q ∈ w767092 g, ¬ O.valuation (D'.c q.1 q.2) < 1 := by
  by_contra h
  push Not at h
  exact (w528839 O g D₀ D₀ hg h₀).2.2 hδ _ (IsLocalRing.residue O) (maximal L O g D₀ D' Φ hg hs h₀ hV hN hiso h)

private lemma w083658 {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → ℕ × ℤ} {cell : Fin Q.r → Finset ℕ}
    (hQ : w012522 g S₀ Q co cell) {q : ℕ × ℤ} (hq : q ∈ w767092 g) : ∃ p ∈ Q.w739387, co p = q := by
  have hq' : q ∈ (w740608 g : Set (ℕ × ℤ)) := by
    simp only [w767092, w740608, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_range] at hq ⊢
    omega
  obtain ⟨p, hp⟩ := hQ.box.1 ▸ hq'
  exact ⟨p, (hQ.box.2.2 p).2 (hp ▸ hq), hp⟩

private lemma w973904 {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → ℕ × ℤ} {cell : Fin Q.r → Finset ℕ}
    (hQ : w012522 g S₀ Q co cell) {L : Type} [Field L] [CharZero L] {x : Fin Q.N → L} (hx : Q.w884527 x) :
    ∃ C : w569116 L g, C.w232148 S₀ ∧ C.v812463 co = x :=
  (hQ.point L x).1 hx.1

theorem w998166 : w297483 := by
  intro cells maximal w528839 w457980 g S₀ Q co cell hg hQ
  have hwt : ∀ p, Q.wt p = (co p).2 := hQ.box.2.1
  have hcell : ∀ p, co p ∈ w740608 g := fun p => by
    have h : co p ∈ Set.range co := Set.mem_range_self p
    rw [hQ.box.1] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun p hp => ?_, fun p hp => ?_⟩
    · rw [hQ.w849280.1]
      exact Nat.factorial_pos _
    · have hb := hcell p
      simp only [w740608, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hb
      have h1 : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have h2 : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
      have h3 : (4 * (g : ℤ) + 2) ^ 2 = (((4 * g + 2) ^ 2 : ℕ) : ℤ) := by push_cast; ring
      rw [h3] at hb
      rw [hwt] at hp ⊢
      rw [hQ.w849280.1, small, ← Int.natAbs_dvd]
      refine Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial (Int.natAbs_pos.mpr hp) ?_)
      generalize (4 * g + 2) ^ 2 = M at h1 h2 hb
      omega
    · rw [hwt]
      have h := (hQ.box.2.2 p).1 hp
      simp only [w767092, Finset.mem_product, Finset.mem_Icc] at h
      omega
  · intro L _ _ x hx
    obtain ⟨C, hC, rfl⟩ := w973904 hQ hx
    have w852606 : C.w184541 fun _ : Unit => 1 := ((w457980 g S₀ Q co cell hg hQ L).1 C hC).1.1 hx
    refine ⟨?_, fun p hp => ?_, fun z hz => ?_, fun μ hμ => ?_⟩
    · refine (hQ.w382262 L C hC (Q.base, C.v812463 co)).2 ⟨0, C, ?_, rfl⟩
      rw [hQ.cells.1]
      exact w870819 cells hg hC
    · rw [hwt] at hp
      rw [hwt]
      simp only [w569116.v812463]
      rcases hp.lt_or_eq with h | h
      · exact Or.inl (hC.2.1 _ _ h)
      · by_cases hj : (co p).1 ∈ C.w658876
        · left
          simp [w569116.c, hC.1.zero _ hj]
        · right
          refine ⟨h, ?_⟩
          rw [w569116.c, h, zero_sub]
          simpa using hC.1.w730648 _ hj _ hj
    · obtain ⟨b, D, hD, hz⟩ := (hQ.w382262 L C hC z).1 hz
      have w149565 := hD.1.2.1
      obtain ⟨Φ, hΦ, -⟩ := hD.1.2.2.2
      have w321252 := (w528839 L g C D hg hC.1).2.1 1 Φ w149565 hΦ w852606
      by_contra w713276
      push Not at w713276
      refine w193457 cells w528839 hg w149565 w321252 ((cells.w634955 L g D hg w149565).2.1 (w165284 L g).ne_zero hD.2.1 ?_)
      intro q hq
      obtain ⟨p, hp, rfl⟩ := w083658 hQ hq
      rw [← hz] at w713276
      exact w713276 p hp
    · obtain ⟨C', Φ, w064665, w890153, hiso, -, -, hN, hE⟩ :=
        (cells.w930249.w814691 L g C hC.1).2.2.2.2.1 (Units.mk0 μ hμ)
      have w734129 : C'.v812463 co = Q.v563462 μ (C.v812463 co) := by
        funext p
        simp only [w569116.v812463, System.v563462, w890153.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have w746037 : C'.w232148 S₀ := ⟨w064665, hE hC.2.1, hN hC.2.2.1, w890153.1.trans hC.2.2.2⟩
      have w303573 := (w528839 L g C C' hg hC.1).2.1 _ Φ w064665 hiso w852606
      refine ⟨w734129 ▸ ((w457980 g S₀ Q co cell hg hQ L).1 C' w746037).1.2 w303573, fun z hz => ?_⟩
      obtain ⟨b, D, hD, hz⟩ := (hQ.w382262 L C hC z).1 hz
      obtain ⟨D', Ψ, w355472, w613677, -⟩ := (cells.w930249.w814691 L g D hD.1.2.1).2.2.2.2.1 (Units.mk0 μ hμ)
      obtain ⟨b', hb'⟩ := (w528839 L g C D hg hC.1).1 _ C' D' _ b w890153 w613677 hD
      rw [← w734129]
      refine (hQ.w382262 L C' w746037 _).2 ⟨b', D', hb', ?_⟩
      rw [← hz]
      funext p
      simp only [w569116.v812463, System.v563462, w613677.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  · intro L _ _ x S b hx hS v w573381
    obtain ⟨C, hC, rfl⟩ := w973904 hQ hx
    exact hQ.w199536 L C S b hC hS v w573381
  · intro L _ _ x O hx hW z hz hO hl
    obtain ⟨C, hC, rfl⟩ := w973904 hQ hx
    obtain ⟨b, D, hD, hz2⟩ := (hQ.w382262 L C hC z).1 hz
    rw [hQ.w849280.1] at hW
    have hs : IsUnit (small g : O) := w142340 hW
    have w886360 : ∀ p, D.v812463 co p ∈ O := by rw [hz2]; exact hO
    obtain ⟨D₀, h₀, w428092, hiff⟩ :=
      (w457980 g S₀ Q co cell hg hQ L).2.2 O D z.1 hs hD.1.2.1 hD.2.1 hD.1.2.2.1 w886360
    have hδ₀ := hiff.1 (by rw [hz2]; exact hl)
    refine ⟨?_, fun η hη => ?_⟩
    · obtain ⟨q, hq, hnot⟩ := w414028 maximal w528839 hg hs h₀ hδ₀ hD.1.2.1 hD.2.1
        (by rw [w428092]; exact w891540 cells D)
      obtain ⟨p, hp, rfl⟩ := w083658 hQ hq
      refine ⟨p, hp, ?_⟩
      rw [← hz2]
      exact le_antisymm ((O.valuation_le_one_iff _).2 (w886360 p)) (not_lt.1 hnot)
    · have w458178 : η ≠ 0 := by
        rintro rfl
        simp at hη
      have w293111 : η ∈ O := (O.valuation_le_one_iff _).1 hη.le
      obtain ⟨u, hu⟩ := (O.valuation_eq_one_iff ⟨η, w293111⟩).2 hη
      have w462571 : ∀ w : ℤ, O.subtype ↑(u ^ w) = η ^ w := fun w => by
        have h : ((Units.map (O.subtype : O →* L) (u ^ w) : Lˣ) : L) = η ^ w := by
          rw [map_zpow, Units.val_zpow_eq_zpow_val, Units.coe_map, hu]
          rfl
        exact h
      obtain ⟨D', -, w355472, w613677, -, -, -, hN', -⟩ :=
        (cells.w930249.w814691 L g D hD.1.2.1).2.2.2.2.1 (Units.mk0 η w458178)
      obtain ⟨E, Ψ, w736808, w186655, w379244, -⟩ := (cells.w930249.w814691 O g D₀ h₀).2.2.2.2.1 u
      have w691749 := (w528839 O g D₀ E hg h₀).2.1 u Ψ w736808 w379244 hδ₀
      have hc : D'.v812463 co = Q.v563462 η z.2 := by
        rw [← hz2]
        funext p
        simp only [w569116.v812463, System.v563462, w613677.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have w564812 : ∀ p, D'.v812463 co p ∈ O := fun p => by
        rw [hc]
        refine O.mul_mem _ _ ((O.valuation_le_one_iff _).1 ?_) (hO p)
        rw [map_zpow₀, hη, one_zpow]
      obtain ⟨E', -, w185056, w987937⟩ :=
        (w457980 g S₀ Q co cell hg hQ L).2.2 O D' z.1 hs w355472 (hN' hD.2.1) (w613677.1.trans hD.1.2.2.1) w564812
      have w057408 : E.map O.subtype = D' := by
        refine w948036 ?_ fun j w => ?_
        · rw [w613677.1, ← w428092]
          exact w186655.1
        · rw [w613096, w186655.2, map_mul, w462571, ← w613096, w428092, w613677.2, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have w004449 : E' = E := v439727 (ρ := O.subtype) Subtype.val_injective (w185056.trans w057408.symm)
      rw [w004449] at w987937
      rw [← hc]
      exact w987937.2 w691749
  · rintro L _ _ x O hx w960047 ⟨z, hz, hO, hl⟩ z' hz'
    obtain ⟨C, hC, rfl⟩ := w973904 hQ hx
    obtain ⟨b, D, hD, hz2⟩ := (hQ.w382262 L C hC z).1 hz
    obtain ⟨b', D', hD', w382720⟩ := (hQ.w382262 L C hC z').1 hz'
    have hs : IsUnit (small g : O) := w112020 w960047
    have w886360 : ∀ p, D.v812463 co p ∈ O := by rw [hz2]; exact hO
    obtain ⟨D₀, h₀, w428092, hiff⟩ :=
      (w457980 g S₀ Q co cell hg hQ L).2.2 O D z.1 hs hD.1.2.1 hD.2.1 hD.1.2.2.1 w886360
    have hδ₀ := hiff.1 (by rw [hz2]; exact hl)
    obtain ⟨Φ, hΦ, -⟩ := hD.1.2.2.2
    obtain ⟨Ψ, hΨ, -⟩ := hD'.1.2.2.2
    obtain ⟨q, hq, hnot⟩ := w414028 maximal w528839 hg hs h₀ hδ₀ hD'.1.2.1 hD'.2.1
      (by rw [w428092]; exact w966636 cells hΦ hΨ)
    obtain ⟨p, hp, rfl⟩ := w083658 hQ hq
    refine ⟨p, hp, ?_⟩
    rw [one_zpow, map_one, ← w382720]
    exact not_lt.1 hnot

end w439130.w705092.w541206.w911996
