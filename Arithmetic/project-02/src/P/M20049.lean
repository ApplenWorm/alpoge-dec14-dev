import P.M30599

open scoped LaurentSeries
open MvPolynomial

namespace w439130.w705092.w494574.w911996
open Cone

variable {g n : ℕ}

private lemma w165284 (L : Type) [Field L] [CharZero L] (g : ℕ) : IsUnit (w541206.small g : L) :=
  IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private lemma w142340 {L : Type} [Field L] {O : ValuationSubring L}
    (h : O.valuation (w541206.small g : L) = 1) : IsUnit (w541206.small g : O) :=
  (O.valuation_eq_one_iff _).2 (by simpa using h)

private lemma w112020 {L : Type} [Field L] [CharZero L] {O : ValuationSubring L}
    (h : ∀ c : ℚ, (c : L) ∈ O) : IsUnit (w541206.small g : O) := by
  have w713276 : (w541206.small g : L) ≠ 0 := (w165284 L g).ne_zero
  refine isUnit_iff_exists_inv.2 ⟨⟨(w541206.small g : L)⁻¹, by simpa using h (w541206.small g : ℚ)⁻¹⟩, Subtype.ext ?_⟩
  simp [w713276]

private lemma w613096 {R R' : Type} [CommRing R] [CommRing R'] (C : w541206.w569116 R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) :=
  rfl

private lemma w948036 {R : Type} [CommRing R] {C C' : w541206.w569116 R g} (hg : C.w658876 = C'.w658876)
    (hc : ∀ j w, C.c j w = C'.c j w) : C = C' := by
  cases C
  cases C'
  simp only at hg
  subst hg
  congr
  funext j
  ext n
  simpa [w541206.w569116.c] using hc j (n + j)

private lemma w472627 {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'}
    (hρ : Function.Injective ρ) {C C' : w541206.w569116 R g} (h : C.map ρ = C'.map ρ) : C = C' := by
  have hg : C.w658876 = C'.w658876 := by simpa [w541206.w569116.map] using congrArg w541206.w569116.w658876 h
  exact w948036 hg fun j w => hρ (by rw [← w613096, ← w613096, h])

private lemma v439727 {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    {M M' : v296206 R g n} (h : M.map ρ = M'.map ρ) : M = M' := by
  have hc : M.tow569116 = M'.tow569116 := w472627 hρ (congrArg v296206.tow569116 h)
  have w573381 : M.val = M'.val := by
    funext i j
    exact hρ (congrFun (congrFun (congrArg v296206.val h) i) j)
  cases M
  cases M'
  simp only at hc w573381
  subst hc w573381
  rfl

private lemma w919503 {R R' : Type} [CommRing R] [CommRing R'] (M : v296206 R g n) (ρ : R →+* R') (p : v185394 n) :
    (M.map ρ).v493246 p = ρ (M.v493246 p) := by
  rcases p with ⟨j, w⟩ | ⟨i, k⟩ <;> rfl

private lemma w891540 (cells : w541206.v476208.v174840) {R : Type} [CommRing R] (C : w541206.w569116 R g) :
    C.v463352 C 1 AlgEquiv.refl :=
  ⟨(cells.w930249.w700253 R).1, by rw [AlgEquiv.refl_toAlgHom, Subalgebra.map_id]⟩

private lemma w966636 (cells : w541206.v476208.v174840) {R : Type} [CommRing R] {C D D' : w541206.w569116 R g}
    {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.v463352 D 1 Φ) (h' : C.v463352 D' 1 Ψ) : D.v463352 D' 1 (Φ.symm.trans Ψ) := by
  have hc := ((cells.w930249.w700253 R).2 1).2 Φ h.1
  have hc' := ((cells.w930249.w700253 R).2 1⁻¹).2 Φ.symm hc.1
  refine ⟨by simpa using hc'.2.1 1 Ψ h'.1, ?_⟩
  rw [← h.2, ← h'.2, Subalgebra.map_map]
  congr 1
  ext y
  simp

private lemma w549895 {R : Type} [CommRing R] {M : v296206 R g n} (h : M.v407544) :
    M.tow569116.w184541 fun _ : Unit => 1 := fun L _ _ ρ =>
  ⟨fun _ => ((h L ρ).1 ⟨(), by simp⟩).1, fun _ => ⟨(), by simp⟩⟩

private lemma w870819 (cells : w541206.v476208.v174840) (w284780 : w112589) {L : Type} [Field L] [CharZero L]
    {M : v296206 L g n} {S : Finset ℕ} (hg : 0 < g) (hM : M.w232148 S) : M.w869807 S 0 M := by
  obtain ⟨⟨hV, hE, hN, hS⟩, w940844⟩ := hM
  have w044520 : M.v688623 (0 : Fin (2 * g) → L) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 := by
    simp only [w541206.w569116.v688623, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    exact hN.1
  refine ⟨⟨⟨fun _ _ => rfl, hV, hS, AlgEquiv.refl, w891540 cells M.tow569116, w044520⟩, hN,
    (cells.normalForm L g M.tow569116 hg (w165284 L g) hV hE).1⟩, w940844, AlgEquiv.refl,
    (w284780 L g n M hg w940844).1, w044520⟩

private lemma w193457 (cells : w541206.v476208.v174840) (w528839 : w541206.w110070) {L : Type} [Field L]
    {D : w541206.w569116 L g} (hg : 0 < g) (hD : D.v225906) (hδ : D.w184541 fun _ : Unit => 1) : ¬ D.w839332 := fun hb =>
  (w528839 L g D D hg hD).2.2 hδ L (RingHom.id L) ((cells.w634955 L g D hg hD).2.2.2 L (RingHom.id L) hb)

private lemma w414028 (maximal : w541206.v150027) (w528839 : w541206.w110070) {L : Type} [Field L]
    {O : ValuationSubring L} (hg : 0 < g) (hs : IsUnit (w541206.small g : O)) {D₀ : w541206.w569116 O g}
    {D' : w541206.w569116 L g} {Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩} (h₀ : D₀.v225906) (hδ : D₀.w184541 fun _ : Unit => 1)
    (hV : D'.v225906) (hN : D'.v645707) (hiso : (D₀.map O.subtype).v463352 D' 1 Φ) :
    ∃ q ∈ w541206.w767092 g, ¬ O.valuation (D'.c q.1 q.2) < 1 := by
  by_contra h
  push Not at h
  exact (w528839 O g D₀ D₀ hg h₀).2.2 hδ _ (IsLocalRing.residue O) (maximal L O g D₀ D' Φ hg hs h₀ hV hN hiso h)

private lemma w817748 (cells : w541206.v476208.v174840) {R : Type} [CommRing R] {M M' : v296206 R g n} {μ : Rˣ}
    (hV : M.tow569116.v225906) (hN : M.v645707) (h : M.w644832 μ M') : M'.v645707 := by
  obtain ⟨C', -, -, w890153, -, -, -, hN', -⟩ := (cells.w930249.w814691 R g M.tow569116 hV).2.2.2.2.1 μ
  have hC : M'.tow569116 = C' := w948036 (h.1.trans w890153.1.symm) fun j w => by
    have hj := h.2 (Sum.inl (j, w))
    simp only [v296206.v493246, Sum.elim_inl, v185394.v668546] at hj
    rw [hj, w890153.2]
  have hC' : C'.v645707 := hN' hN
  rw [← hC] at hC'
  exact hC'

private lemma w514788 {p : v185394 n} (hp : p ∈ w740608 g n) : p.v668546.natAbs ≤ (4 * g + 2) ^ 4 := by
  have h1 : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  rcases p with ⟨j, w⟩ | ⟨i, k⟩
  · rw [w740608, Finset.inl_mem_disjSum] at hp
    simp only [w541206.w740608, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
    have h3 : (4 * (g : ℤ) + 2) ^ 2 = (((4 * g + 2) ^ 2 : ℕ) : ℤ) := by push_cast; ring
    rw [h3] at hp
    simp only [v185394.v668546, Sum.elim_inl]
    generalize (4 * g + 2) ^ 2 = M at h1 h2 hp
    omega
  · rw [w740608, Finset.inr_mem_disjSum] at hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc] at hp
    simp only [v185394.v668546, Sum.elim_inr, Int.natAbs_natCast]
    omega

private lemma v195959 (hg : 0 < g) {p : v185394 n} (hp : p ∈ w767092 g n) : 0 < p.v668546 := by
  rcases p with ⟨j, w⟩ | ⟨i, k⟩
  · rw [w767092, Finset.inl_mem_disjSum] at hp
    simp only [w541206.w767092, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [v185394.v668546, Sum.elim_inl]
    omega
  · rw [w767092, Finset.inr_mem_disjSum] at hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc] at hp
    simp only [v185394.v668546, Sum.elim_inr]
    omega

private lemma w083658 {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → v185394 n} {cell : Fin Q.r → Finset ℕ}
    (hQ : w012522 g n S₀ Q co cell) {q : ℕ × ℤ} (hq : q ∈ w541206.w767092 g) : ∃ p ∈ Q.w739387, co p = Sum.inl q := by
  have hq' : (Sum.inl q : v185394 n) ∈ w740608 g n := by
    rw [w740608, Finset.inl_mem_disjSum]
    simp only [w541206.w767092, w541206.w740608, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hq ⊢
    omega
  have hr : (Sum.inl q : v185394 n) ∈ Set.range co := by
    rw [hQ.box.1]
    exact hq'
  obtain ⟨p, hp⟩ := hr
  refine ⟨p, (hQ.box.2.2 p).2 ?_, hp⟩
  rw [hp, w767092, Finset.inl_mem_disjSum]
  exact hq

theorem w530264 : w778731 := by
  intro w436464 w284780 table g n S₀ Q co cell hg hQ
  have cells := w436464.cells
  have hwt : ∀ p, Q.wt p = (co p).v668546 := hQ.box.2.1
  have hcell : ∀ p, co p ∈ w740608 g n := fun p => by
    have h : co p ∈ Set.range co := Set.mem_range_self p
    rw [hQ.box.1] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun p hp => ?_, fun p hp => ?_⟩
    · rw [hQ.w849280.1]
      exact Nat.factorial_pos _
    · rw [hwt] at hp ⊢
      rw [hQ.w849280.1, w541206.small, ← Int.natAbs_dvd]
      exact Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial (Int.natAbs_pos.mpr hp) (w514788 (hcell p)))
    · rw [hwt]
      exact v195959 hg ((hQ.box.2.2 p).1 hp)
  · intro L _ _ x hx
    obtain ⟨M, hM, rfl⟩ := (hQ.point L x).1 hx.1
    have w926297 : M.v407544 := ((table g n S₀ Q co cell hg hQ L).1 M hM).1.1 hx
    have w947525 := w284780 L g n M hg hM.2
    refine ⟨?_, fun p hp => ?_, fun z hz => ?_, fun μ hμ => ?_⟩
    · refine (hQ.w382262 L M hM (Q.base, M.v493246 ∘ co)).2 ⟨0, M, ?_, rfl⟩
      rw [hQ.cells.1]
      exact w870819 cells w284780 hg hM
    · rw [hwt] at hp ⊢
      simp only [Function.comp_apply]
      rcases w734129 : co p with ⟨j, w⟩ | ⟨i, k⟩
      · rw [w734129] at hp
        simp only [v185394.v668546, Sum.elim_inl, v296206.v493246] at hp ⊢
        rcases hp.lt_or_eq with h | h
        · exact Or.inl (hM.1.2.1 _ _ h)
        · by_cases hj : j ∈ M.w658876
          · left
            simp [w541206.w569116.c, hM.1.1.zero _ hj]
          · right
            refine ⟨h, ?_⟩
            rw [w541206.w569116.c, h, zero_sub]
            simpa using hM.1.1.w730648 _ hj _ hj
      · have hk := hcell p
        rw [w734129, w740608, Finset.inr_mem_disjSum] at hk
        simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc] at hk
        rw [w734129] at hp
        simp only [v185394.v668546, Sum.elim_inr] at hp
        omega
    · obtain ⟨b, D, hD, hz⟩ := (hQ.w382262 L M hM z).1 hz
      obtain ⟨Φ, hΦ, -⟩ := hD.2.2
      have w149565 : D.v225906 := hD.2.1
      have w321252 : D.tow569116.w184541 fun _ : Unit => 1 :=
        w549895 ((w947525.2.2.2.1 D 1 Φ w149565 hΦ).2.1 w926297)
      by_contra w713276
      push Not at w713276
      refine w193457 cells w436464.scale hg w149565.1 w321252
        ((cells.w634955 L g D.tow569116 hg w149565.1).2.1 (w165284 L g).ne_zero hD.1.2.1 ?_)
      intro q hq
      obtain ⟨p, hp, hcop⟩ := w083658 hQ hq
      have h0 := w713276 p hp
      rw [← hz] at h0
      simpa [v296206.v493246, hcop] using h0
    · obtain ⟨M', Φ, w860333, w890153, hiso, w365541⟩ := w947525.2.1 (Units.mk0 μ hμ)
      have w734129 : M'.v493246 ∘ co = Q.v563462 μ (M.v493246 ∘ co) := by
        funext p
        simp only [Function.comp_apply, System.v563462, w890153.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have w578400 : M'.w232148 S₀ := w365541 S₀ hM
      have w897748 : M'.v407544 := (w947525.2.2.2.1 M' _ Φ w860333 hiso).2.1 w926297
      refine ⟨w734129 ▸ ((table g n S₀ Q co cell hg hQ L).1 M' w578400).1.2 w897748, fun z hz => ?_⟩
      obtain ⟨b, D, hD, hz⟩ := (hQ.w382262 L M hM z).1 hz
      obtain ⟨D', -, -, w613677, -⟩ := (w284780 L g n D hg hD.2.1).2.1 (Units.mk0 μ hμ)
      obtain ⟨b', hb'⟩ := w947525.2.2.2.2.1 _ M' D D' (cell z.1) b w890153 w613677 hD
      rw [← w734129]
      refine (hQ.w382262 L M' w578400 _).2 ⟨b', D', hb', ?_⟩
      rw [← hz]
      funext p
      simp only [Function.comp_apply, System.v563462, w613677.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  · intro L _ _ x S b hx hS v w573381
    obtain ⟨M, hM, rfl⟩ := (hQ.point L x).1 hx.1
    exact hQ.w199536 L M S b hM hS v w573381
  · intro L _ _ x O hx hW z hz hO hl
    obtain ⟨M, hM, rfl⟩ := (hQ.point L x).1 hx.1
    obtain ⟨b, D, hD, hz2⟩ := (hQ.w382262 L M hM z).1 hz
    rw [hQ.w849280.1] at hW
    have hs : IsUnit (w541206.small g : O) := w142340 hW
    have w886360 : ∀ p, D.v493246 (co p) ∈ O := fun p => by
      have h := hO p
      rw [← hz2] at h
      exact h
    have w434411 := table g n S₀ Q co cell hg hQ L
    obtain ⟨D₀, h₀, w428092, hiff⟩ := w434411.2.2 O D z.1 hs hD.2.1 hD.1.2.1 hD.1.1.2.2.1 w886360
    have hδ₀ : D₀.v407544 := hiff.1 (by rw [hz2]; exact hl)
    have w053530 : D₀.tow569116.map O.subtype = D.tow569116 := congrArg v296206.tow569116 w428092
    refine ⟨?_, fun η hη => ?_⟩
    · obtain ⟨q, hq, hnot⟩ := w414028 w436464.maximal w436464.scale hg hs h₀.1 (w549895 hδ₀)
        hD.2.1.1 hD.1.2.1 (by rw [w053530]; exact w891540 cells D.tow569116)
      obtain ⟨p, hp, hcop⟩ := w083658 hQ hq
      refine ⟨p, hp, ?_⟩
      have hmem : D.c q.1 q.2 ∈ O := by simpa [v296206.v493246, hcop] using w886360 p
      rw [← hz2]
      simp only [Function.comp_apply, hcop, v296206.v493246, Sum.elim_inl]
      exact le_antisymm ((O.valuation_le_one_iff _).2 hmem) (not_lt.1 hnot)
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
      have w911404 := w284780 L g n D hg hD.2.1
      obtain ⟨D', -, w355472, w613677, -⟩ := w911404.2.1 (Units.mk0 η w458178)
      obtain ⟨E, Ψ, w736808, w186655, w379244, -⟩ := (w284780 O g n D₀ hg h₀).2.1 u
      have w691749 : E.v407544 := ((w284780 O g n D₀ hg h₀).2.2.2.1 E u Ψ w736808 w379244).2.1 hδ₀
      have hc : D'.v493246 ∘ co = Q.v563462 η z.2 := by
        rw [← hz2]
        funext p
        simp only [Function.comp_apply, System.v563462, w613677.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have w564812 : ∀ p, D'.v493246 (co p) ∈ O := fun p => by
        have h : (D'.v493246 ∘ co) p ∈ O := by
          rw [hc]
          refine O.mul_mem _ _ ((O.valuation_le_one_iff _).1 ?_) (hO p)
          rw [map_zpow₀, hη, one_zpow]
        exact h
      obtain ⟨E', -, w185056, w987937⟩ := w434411.2.2 O D' z.1 hs w355472 (w817748 cells hD.2.1.1 hD.1.2.1 w613677)
        (w613677.1.trans hD.1.1.2.2.1) w564812
      have w057408 : E.map O.subtype = D' := by
        refine w911404.2.2.1 (Units.mk0 η w458178) _ _ ⟨?_, fun p => ?_⟩ w613677
        · rw [← w428092]
          exact w186655.1
        · rw [← w428092, w919503, w919503, w186655.2, map_mul, w462571, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have w004449 : E' = E := v439727 (ρ := O.subtype) Subtype.val_injective (w185056.trans w057408.symm)
      rw [w004449] at w987937
      rw [← hc]
      exact w987937.2 w691749
  · rintro L _ _ x O hx w960047 ⟨z, hz, hO, hl⟩ z' hz'
    obtain ⟨M, hM, rfl⟩ := (hQ.point L x).1 hx.1
    obtain ⟨b, D, hD, hz2⟩ := (hQ.w382262 L M hM z).1 hz
    obtain ⟨b', D', hD', w382720⟩ := (hQ.w382262 L M hM z').1 hz'
    have hs : IsUnit (w541206.small g : O) := w112020 w960047
    have w886360 : ∀ p, D.v493246 (co p) ∈ O := fun p => by
      have h := hO p
      rw [← hz2] at h
      exact h
    obtain ⟨D₀, h₀, w428092, hiff⟩ :=
      (table g n S₀ Q co cell hg hQ L).2.2 O D z.1 hs hD.2.1 hD.1.2.1 hD.1.1.2.2.1 w886360
    have hδ₀ : D₀.v407544 := hiff.1 (by rw [hz2]; exact hl)
    have w053530 : D₀.tow569116.map O.subtype = D.tow569116 := congrArg v296206.tow569116 w428092
    obtain ⟨Φ, hΦ, -⟩ := hD.1.1.2.2.2
    obtain ⟨Ψ, hΨ, -⟩ := hD'.1.1.2.2.2
    obtain ⟨q, hq, hnot⟩ := w414028 w436464.maximal w436464.scale hg hs h₀.1 (w549895 hδ₀)
      hD'.2.1.1 hD'.1.2.1 (by rw [w053530]; exact w966636 cells hΦ hΨ)
    obtain ⟨p, hp, hcop⟩ := w083658 hQ hq
    refine ⟨p, hp, ?_⟩
    rw [one_zpow, map_one, ← w382720]
    simpa [v296206.v493246, hcop] using not_lt.1 hnot

end w439130.w705092.w494574.w911996
