import P.M31198

noncomputable section

open scoped LaurentSeries
open IsLocalRing NumberField

namespace w439130.w705092.w541206.w911996
open Cone v476208

variable {g : ℕ}

private theorem w974962 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (C : w569116 R g) (j : ℕ)
    (w : ℤ) : (C.map ρ).c j w = ρ (C.c j w) := rfl

private theorem w978992 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (ρ : R →+* R')
    (ρ' : R' →+* R'') (C : w569116 R g) : (C.map ρ).map ρ' = C.map (ρ'.comp ρ) := rfl

private theorem w882222 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') {C : w569116 R g}
    (h : C.w184541 fun _ : Unit => (1 : R)) : (C.map ρ).w184541 fun _ : Unit => (1 : R') := by
  intro L _ _ ρ₀
  rw [w978992]
  simpa using h L (ρ₀.comp ρ)

private theorem w001678 (w005232 : w857110) {R : Type} [CommRing R] {C C' C'' : w569116 R g} {μ ν : Rˣ}
    {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.v463352 C' μ Φ) (h' : C'.v463352 C'' ν Ψ) : C.v463352 C'' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((w005232 R).2 μ).2 Φ h.1).2.1 ν Ψ h'.1, ?_⟩
  rw [← h'.2, ← h.2, Subalgebra.map_map]
  rfl

private theorem w485366 (w005232 : w857110) {R : Type} [CommRing R] {C C' : w569116 R g} {μ : Rˣ}
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.v463352 C' μ Φ) : C'.v463352 C μ⁻¹ Φ.symm := by
  refine ⟨(((w005232 R).2 μ).2 Φ h.1).1, ?_⟩
  have e : ((Φ.symm : R⸨X⸩ →ₐ[R] R⸨X⸩).comp (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩)) = AlgHom.id R _ := by
    ext y; simp
  rw [← h.2, Subalgebra.map_map, e, Subalgebra.map_id]

private theorem w230954 (w005232 : w857110) {R : Type} [CommRing R] {C C' : w569116 R g}
    (h : C.ring = C'.ring) : C.v463352 C' 1 AlgEquiv.refl :=
  ⟨(w005232 R).1, by rw [← h, AlgEquiv.refl_toAlgHom, Subalgebra.map_id]⟩

private theorem v187437 (hb : w589792) (w005232 : w857110) {R R' : Type} [CommRing R] [CommRing R']
    (ρ : R →+* R') {C C' : w569116 R g} (hC : C.v225906) (hC' : C'.v225906) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h : C.v463352 C' μ Φ) : ∃ Φ', (C.map ρ).v463352 (C'.map ρ) (Units.map (ρ : R →* R') μ) Φ' := by
  obtain ⟨Φ', h1, h2⟩ := (((w005232 R).2 μ).2 Φ h.1).2.2.1 R' ρ
  exact ⟨Φ', ((hb R g C hC).2.2.2.2.2.1 R' ρ).2.2.2.2 C' μ Φ Φ' hC' h h1 h2⟩

private def w730568 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') : R⸨X⸩ →+ R'⸨X⸩ where
  toFun y := y.map ρ
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

private theorem w322490 (hb : w589792) {R K : Type} [CommRing R] [CommRing K] (α : R →+* K)
    (hα : Function.Injective α) {A B : w569116 R g} (hA : A.v225906) (hB : B.v225906)
    (h : (A.map α).ring ≤ (B.map α).ring) : A.ring ≤ B.ring := by
  rw [w569116.ring, Algebra.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  have hmem : (A.f j).map α ∈ (B.map α).ring :=
    h (((hb R g A hA).2.2.2.2.2.1 K α).2.2.2.1 _ (Algebra.subset_adjoin ⟨j, rfl⟩))
  have w145841 := ((hb R g B hB).2.2.2.2.2.1 K α).1
  have e1 := ((hb K g (B.map α) w145841).1 _).1 hmem
  have hinj : Function.Injective (w730568 α) := by
    intro a b hab
    ext n
    exact hα (congrArg (fun y : K⸨X⸩ => y.coeff n) hab)
  refine ((hb R g B hB).1 _).2 (hinj ?_)
  rw [AddMonoidHom.map_finsum_of_injective _ hinj]
  refine e1.trans (finsum_congr fun l => ?_)
  ext n
  simp [w730568, w569116.map]

private theorem w104209 {A B ι : Type} [CommRing A] [CommRing B] (f : A →+* B) (y : ι → A)
    (p : MvPolynomial ι ℤ) : f (MvPolynomial.aeval y p) = MvPolynomial.aeval (f ∘ y) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem w491197 (cells : v174840) {O' K' : Type} [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [IsAdicComplete (maximalIdeal O') O'] [Field K'] [Algebra O' K']
    [IsFractionRing O' K'] (hg : 0 < g) (w740289 : IsUnit (small g : O')) {D : w569116 O' g} (hD : D.v225906) :
    ∃ (D' : w569116 O' g) (Φ : O'⸨X⸩ ≃ₐ[O'] O'⸨X⸩), D'.v225906 ∧ D'.v645707 ∧ IsUnit D'.v511422 ∧ D.v463352 D' 1 Φ := by
  have hb := cells.w930249.w814691
  have w005232 := cells.w930249.w700253
  set α := algebraMap O' K'
  have hα : Function.Injective α := IsFractionRing.injective O' K'
  have w202556 := ((hb O' g D hD).2.2.2.2.2.1 K' α).1
  obtain ⟨D₁, w731726, w633072, w886878⟩ := cells.model O' K' g (D.map α) hg w202556
    (fun j hj => ⟨(D.map α).f j, Algebra.subset_adjoin ⟨j, rfl⟩, (hb K' g _ w202556).2.1 j hj.1,
      fun n => RingHom.mem_range.2 ⟨_, rfl⟩⟩)
    (fun h _ => ⟨1, one_ne_zero, fun n => by rw [one_smul]; exact RingHom.mem_range.2 ⟨_, rfl⟩⟩)
  have w813807 := ((hb O' g D₁ w731726).2.2.2.2.2.1 K' α).1
  have heq : D.ring = D₁.ring := le_antisymm (w322490 hb α hα hD w731726 w633072.ge)
    (w322490 hb α hα w731726 hD w633072.le)
  obtain ⟨b, D', w050337⟩ := cells.w754315 O' g D₁ hg w740289 w731726 w886878
  obtain ⟨⟨-, hD', -, Φ, hΦ, -⟩, hn, hj⟩ := w050337
  have h := w001678 w005232 (w230954 w005232 heq) hΦ
  rw [one_mul] at h
  exact ⟨D', _, hD', hn, hj, h⟩

private theorem w593029 {L : Type} [Field L] {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → ℕ × ℤ}
    {cell : Fin Q.r → Finset ℕ} (hQ : w012522 g S₀ Q co cell) {C C' : w569116 L g} {μ : Lˣ} (hs : C.w644832 μ C') :
    C'.v812463 co = Q.v563462 (μ : L) (C.v812463 co) := by
  funext p
  simp only [w569116.v812463, System.v563462]
  rw [hs.2, hQ.box.2.1 p, Units.val_zpow_eq_zpow_val]

private theorem w319573 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') {C C' : w569116 R g} {μ : Rˣ}
    (hs : C.w644832 μ C') : (C.map ρ).w644832 (Units.map (ρ : R →* R') μ) (C'.map ρ) := by
  refine ⟨hs.1, fun j w => ?_⟩
  rw [w974962, w974962, hs.2, map_mul, ← map_zpow, Units.coe_map]
  rfl

private theorem w077564 {R : Type} [CommRing R] {C C' : w569116 R g} {μ : Rˣ} (hs : C.w644832 μ C') :
    C'.w644832 μ⁻¹ C := by
  refine ⟨hs.1.symm, fun j w => ?_⟩
  rw [hs.2, ← mul_assoc, ← Units.val_mul, ← mul_zpow, inv_mul_cancel, one_zpow, Units.val_one, one_mul]

private theorem w011185 (hb : w589792) {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R')
    {C : w569116 R g} {S₀ : Finset ℕ} (h : C.w232148 S₀) : (C.map ρ).w232148 S₀ :=
  ⟨((hb R g C h.1).2.2.2.2.2.1 R' ρ).1, fun j w hw => by rw [w974962, h.2.1 j w hw, map_zero],
    ((hb R g C h.1).2.2.2.2.2.1 R' ρ).2.2.1 h.2.2.1, h.2.2.2⟩

private theorem w439003 (hb : w589792) (w890153 : w110070) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → ℕ × ℤ} {cell : Fin Q.r → Finset ℕ} (hQ : w012522 g S₀ Q co cell) {L : Type} [Field L]
    [CharZero L] {C C' : w569116 L g} (hC : C.w232148 S₀) (hC' : C'.w232148 S₀) {μ : Lˣ} (hs : C.w644832 μ C')
    {z : Fin Q.r × (Fin Q.N → L)} (hz : z ∈ Q.w382262 (C.v812463 co)) :
    (z.1, Q.v563462 (μ : L) z.2) ∈ Q.w382262 (C'.v812463 co) := by
  obtain ⟨b, D, w050337, hDz⟩ := (hQ.w382262 L C hC z).1 hz
  obtain ⟨D', -, -, hDs, -⟩ := (hb L g D w050337.1.2.1).2.2.2.2.1 μ
  obtain ⟨b', hb'⟩ := (w890153 L g C D hg hC.1).1 μ C' D' (cell z.1) b hs hDs w050337
  refine (hQ.w382262 L C' hC' _).2 ⟨b', D', hb', ?_⟩
  rw [← hDz]
  exact w593029 hQ hDs

private theorem w194686 (hb : w589792) (w890153 : w110070) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → ℕ × ℤ} {cell : Fin Q.r → Finset ℕ} (hQ : w012522 g S₀ Q co cell) {E : Type} [Field E]
    [CharZero E] {C C' : w569116 E g} (hC : C.w232148 S₀) (hC' : C'.w232148 S₀) {μ : Eˣ} (hs : C.w644832 μ C')
    (h : Q.v149832 (C.v812463 co)) : Q.v149832 (C'.v812463 co) := by
  intro L' _ ρ z hz
  have : CharZero L' := charZero_of_injective_ringHom ρ.injective
  have h1 := w439003 hb w890153 hg hQ (w011185 hb ρ hC') (w011185 hb ρ hC)
    (w077564 (w319573 ρ hs)) (z := z) hz
  obtain ⟨z', hz', w808970⟩ := h L' ρ _ h1
  refine ⟨(z'.1, Q.v563462 (μ : E) z'.2), w439003 hb w890153 hg hQ hC hC' hs hz', ?_⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj w808970
  refine Prod.ext e1 (funext fun p => ?_)
  have w694113 := congrFun e2 p
  simp only [System.v563462, Function.comp_apply, map_mul, map_zpow₀] at w694113 ⊢
  rw [← w694113]
  simp only [Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_coe, inv_zpow]
  rw [← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ ((map_ne_zero ρ).2 μ.ne_zero)), one_mul]

theorem w817417 : w619354 := by
  intro w903181 cells w890153 _ w420304 g S₀ Q co cell hg hQ F _ _ C S hC w926297 E _ _ _ _ hsplit v w573381 hW
  have hb := cells.w930249.w814691
  have w005232 := cells.w930249.w700253
  have hvu : v ∈ v746865.v834982 E (Set.univ : Set (FinitePlace F)) := by
    rw [((w903181.2.2.1 F E).1)]; trivial
  obtain ⟨w, -, hw⟩ := hvu
  have hvw : v ∈ v746865.v834982 E {w} := ⟨w, rfl, hw⟩
  have w945463 : w ∉ S := fun w945463 => w573381 ⟨w, w945463, hw⟩
  have hcomp := (w903181.2.2.1 F E).2.2 w v hvw
  have w895129 : small g ≠ 0 := Nat.factorial_ne_zero _
  have w628883 : w (small g : F) = 1 := (hcomp _).2.1 (by rw [map_natCast, ← hQ.w849280.1]; exact hW)
  obtain ⟨O, D, μ, Ψ, hO, hD, w296089, hiso⟩ := w926297 w w945463
  have w909583 : IsUnit (small g : O) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨(small g : F)⁻¹, (hO _).2 ?_⟩, Subtype.ext ?_⟩
    · rw [map_inv₀, w628883, inv_one]
    · simp [w895129]
  obtain ⟨O', K', L, _, _, _, _, _, _, _, _, ρ, ρ', τ, ι, h1, h2, w107972⟩ := w420304 F E w O hO v hvw
  have : CharZero L := charZero_of_injective_ringHom ι.injective
  have hθ : (τ.comp (algebraMap O' K')).comp ρ = (ι.comp (algebraMap F E)).comp O.subtype := by
    ext a
    have e1 := DFunLike.congr_fun h1 a
    have e2 := DFunLike.congr_fun h2 (a : F)
    simp only [RingHom.comp_apply] at e1 e2 ⊢
    rw [e1]
    exact e2
  set κ : F →+* L := ι.comp (algebraMap F E)
  set σ : O' →+* L := τ.comp (algebraMap O' K')
  have w244455 := ((hb O g D hD).2.2.2.2.2.1 O' ρ).1
  have w666264 : IsUnit (small g : O') := by simpa using w909583.map ρ
  obtain ⟨w475032, Φ, w706330, w049207, w789086, w866938⟩ := w491197 (K' := K') cells hg w666264 w244455
  have w655677 : w475032.w184541 fun _ : Unit => (1 : O') :=
    (w890153 O' g (D.map ρ) w475032 hg w244455).2.1 1 Φ w706330 w866938 (w882222 ρ w296089)
  obtain ⟨Sc, hSc⟩ : w475032.w658876 ∈ Set.range cell := by
    rw [hQ.cells.2.2]; exact ⟨w706330.card, w706330.range⟩
  obtain ⟨l, hl⟩ : ∃ l, IsUnit (MvPolynomial.aeval (w475032.v812463 co) (Q.δ Sc l)) := by
    have hδ := hQ.discr O' w475032 Sc w666264 w706330 w049207 hSc.symm
    set ρ₀ : O' →+* AlgebraicClosure (ResidueField O') :=
      (algebraMap (ResidueField O') (AlgebraicClosure (ResidueField O'))).comp (residue O') with w150613
    have hic := (w655677 _ ρ₀).1 ⟨(), by simp⟩
    obtain ⟨l, hl⟩ := (hδ _ ρ₀).2 hic
    refine ⟨l, ?_⟩
    by_contra w247376
    apply hl
    have hm : MvPolynomial.aeval (w475032.v812463 co) (Q.δ Sc l) ∈ maximalIdeal O' :=
      (mem_maximalIdeal _).2 w247376
    rw [w150613, RingHom.comp_apply, (residue_eq_zero_iff _).2 hm, map_zero]
  obtain ⟨C₁, Φ₁, hC₁, hs, w791546, -, -, hn₁, he₁⟩ := (hb F g C hC.1).2.2.2.2.1 μ
  have w016902 : C₁.w232148 S₀ := ⟨hC₁, he₁ hC.2.1, hn₁ hC.2.2.1, hs.1.trans hC.2.2.2⟩
  obtain ⟨w688386, ha⟩ := v187437 hb w005232 κ hC.1 hC₁ w791546
  have w886360 := ((hb O g D hD).2.2.2.2.2.1 F O.subtype).1
  obtain ⟨w880759, hb'⟩ := v187437 hb w005232 κ hC.1 w886360 hiso
  rw [w978992, ← hθ, ← w978992] at hb'
  obtain ⟨w316549, hc⟩ := v187437 hb w005232 σ w244455 w706330 w866938
  have hL := w001678 w005232 (w001678 w005232 (w485366 w005232 ha) hb') hc
  rw [map_one, mul_one, inv_mul_cancel] at hL
  have w978558 := w011185 hb κ w016902
  have w149333 : IsUnit (small g : L) := (Nat.cast_ne_zero.2 w895129).isUnit
  obtain ⟨bL, hbL, -⟩ := (cells.w628867 L g (C₁.map κ) hg w149333 w978558.1).2 (w475032.map σ) _
    ((hb O' g w475032 w706330).2.2.2.2.2.1 L σ).1 hL (((hb O' g w475032 w706330).2.2.2.2.2.1 L σ).2.2.1 w049207).1
  have w487790 : (C₁.map κ).w869807 (cell Sc) bL (w475032.map σ) := by
    rw [hSc]
    refine ⟨hbL, ((hb O' g w475032 w706330).2.2.2.2.2.1 L σ).2.2.1 w049207, ?_⟩
    rw [((hb O' g w475032 w706330).2.2.2.2.2.1 L σ).2.1]
    exact w789086.map σ
  have w109624 : (Sc, (w475032.map σ).v812463 co) ∈ Q.w382262 ((C₁.map κ).v812463 co) :=
    (hQ.w382262 L _ w978558 _).2 ⟨bL, w475032.map σ, w487790, rfl⟩
  have w006328 := w194686 hb w890153 hg hQ (w011185 hb (algebraMap F E) hC)
    (w011185 hb (algebraMap F E) w016902) (w319573 (algebraMap F E) hs) hsplit
  obtain ⟨z, hz, w808970⟩ := w006328 L ι _ w109624
  obtain ⟨w922698, hz2⟩ := Prod.mk.inj w808970
  have w376653 : ∀ p, ι (z.2 p) = τ (algebraMap O' K' (w475032.v812463 co p)) := fun p => (congrFun hz2 p).symm
  have hx : Q.v563462 (μ : F) (C.v812463 co) = C₁.v812463 co := (w593029 hQ hs).symm
  refine ⟨μ, μ.ne_zero, z, ?_, fun p => ((w107972 _ _ (w376653 p)).1).2 (RingHom.mem_range.2 ⟨_, rfl⟩), ?_, ?_⟩
  · rw [hx]; exact hz
  · refine ⟨l, ?_⟩
    set u := MvPolynomial.aeval (w475032.v812463 co) (Q.δ Sc l)
    set a := MvPolynomial.aeval z.2 (Q.δ z.1 l)
    have w419773 : ι a = τ (algebraMap O' K' u) := by
      rw [w104209, ← w922698, ← hz2]
      change _ = (τ.comp (algebraMap O' K')) u
      rw [w104209]
      rfl
    have w350689 : v a ≤ 1 := ((w107972 _ _ w419773).1).2 (RingHom.mem_range.2 ⟨u, rfl⟩)
    have hane : a ≠ 0 := by
      intro h0
      rw [h0, map_zero] at w419773
      exact (hl.map (τ.comp (algebraMap O' K'))).ne_zero w419773.symm
    have w820045 : ι a⁻¹ = τ (algebraMap O' K' ↑hl.unit⁻¹) := by
      rw [map_units_inv, IsUnit.unit_spec, map_inv₀, map_inv₀, w419773]
    have hai : v a⁻¹ ≤ 1 := ((w107972 _ _ w820045).1).2 (RingHom.mem_range.2 ⟨_, rfl⟩)
    have w728137 : v a * v a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hane, map_one]
    exact le_antisymm w350689 (by nlinarith [apply_nonneg v a, apply_nonneg v a⁻¹])
  · intro a ha
    have hT : IntermediateField.adjoin F (Set.range z.2) ≤ ((τ.fieldRange).comap ι).toIntermediateField
        (fun c => (Subfield.mem_comap).2 (RingHom.mem_fieldRange.2 ⟨ρ' c, DFunLike.congr_fun h2 c⟩)) :=
      IntermediateField.adjoin_le_iff.2 (by
        rintro _ ⟨p, rfl⟩
        exact (Subfield.mem_comap).2 (RingHom.mem_fieldRange.2 ⟨_, (w376653 p).symm⟩))
    obtain ⟨b, hb⟩ := RingHom.mem_fieldRange.1 ((Subfield.mem_comap).1 (hT ha))
    exact (w107972 a b hb.symm).2

end w439130.w705092.w541206.w911996
