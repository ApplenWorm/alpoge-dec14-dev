import P.M30599

noncomputable section

open scoped LaurentSeries
open IsLocalRing NumberField

namespace w439130.w705092.w494574.w911996
open Cone w541206 v476208

variable {g n : ℕ}

private theorem w110777 (w005232 : w541206.w857110) {R : Type} [CommRing R] {C C' C'' : w569116 R g} {μ ν : Rˣ}
    {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.v463352 C' μ Φ) (h' : C'.v463352 C'' ν Ψ) : C.v463352 C'' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((w005232 R).2 μ).2 Φ h.1).2.1 ν Ψ h'.1, ?_⟩
  rw [← h'.2, ← h.2, Subalgebra.map_map]
  rfl

private theorem w714404 (w005232 : w541206.w857110) {R : Type} [CommRing R] {C C' : w569116 R g}
    (h : C.ring = C'.ring) : C.v463352 C' 1 AlgEquiv.refl :=
  ⟨(w005232 R).1, by rw [← h, AlgEquiv.refl_toAlgHom, Subalgebra.map_id]⟩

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
  have heq : D.ring = D₁.ring := le_antisymm (w322490 hb α hα hD w731726 w633072.ge)
    (w322490 hb α hα w731726 hD w633072.le)
  obtain ⟨b, D', w050337⟩ := cells.w754315 O' g D₁ hg w740289 w731726 w886878
  obtain ⟨⟨-, hD', -, Φ, hΦ, -⟩, hn, hj⟩ := w050337
  have h := w110777 w005232 (w714404 w005232 heq) hΦ
  rw [one_mul] at h
  exact ⟨D', _, hD', hn, hj, h⟩

private theorem w919503 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (M : v296206 R g n) :
    (M.map ρ).v493246 = ρ ∘ M.v493246 := by
  funext p
  cases p <;> rfl

private theorem w224480 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (ρ : R →+* R')
    (ρ' : R' →+* R'') (M : v296206 R g n) : (M.map ρ).map ρ' = M.map (ρ'.comp ρ) := rfl

private theorem w978743 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') {M : v296206 R g n}
    (h : M.v407544) : (M.map ρ).v407544 := by
  intro L _ _ ρ₀
  rw [w224480]
  simpa using h L (ρ₀.comp ρ)

private theorem w011185 (hb : w589792) (hml : w112589) (hg : 0 < g) {R R' : Type} [CommRing R]
    [CommRing R'] (ρ : R →+* R') {M : v296206 R g n} {S₀ : Finset ℕ} (h : M.w232148 S₀) : (M.map ρ).w232148 S₀ :=
  ⟨⟨((hb R g M.tow569116 h.1.1).2.2.2.2.2.1 R' ρ).1,
    fun j w hw => by show ρ (M.c j w) = 0; rw [h.1.2.1 j w hw, map_zero],
    ((hb R g M.tow569116 h.1.1).2.2.2.2.2.1 R' ρ).2.2.1 h.1.2.2.1, h.1.2.2.2⟩,
    ((hml R g n M hg h.2).2.2.2.2.2.2 R' ρ).1⟩

private theorem w325838 {L : Type} [Field L] {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → v185394 n}
    {cell : Fin Q.r → Finset ℕ} (hQ : w012522 g n S₀ Q co cell) {M M' : v296206 L g n} {μ : Lˣ}
    (hs : M.w644832 μ M') : M'.v493246 ∘ co = Q.v563462 (μ : L) (M.v493246 ∘ co) := by
  funext p
  simp only [Function.comp_apply, System.v563462]
  rw [hs.2, hQ.box.2.1 p, Units.val_zpow_eq_zpow_val]

private theorem w319573 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') {M M' : v296206 R g n}
    {μ : Rˣ} (hs : M.w644832 μ M') : (M.map ρ).w644832 (Units.map (ρ : R →* R') μ) (M'.map ρ) := by
  refine ⟨hs.1, fun p => ?_⟩
  rw [w919503, w919503, Function.comp_apply, Function.comp_apply, hs.2, map_mul, ← map_zpow, Units.coe_map]
  rfl

private theorem w077564 {R : Type} [CommRing R] {M M' : v296206 R g n} {μ : Rˣ} (hs : M.w644832 μ M') :
    M'.w644832 μ⁻¹ M := by
  refine ⟨hs.1.symm, fun p => ?_⟩
  rw [hs.2, ← mul_assoc, ← Units.val_mul, ← mul_zpow, inv_mul_cancel, one_zpow, Units.val_one, one_mul]

private theorem w439003 (hml : w112589) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → v185394 n} {cell : Fin Q.r → Finset ℕ} (hQ : w012522 g n S₀ Q co cell) {L : Type} [Field L]
    [CharZero L] {M M' : v296206 L g n} (hM : M.w232148 S₀) (hM' : M'.w232148 S₀) {μ : Lˣ} (hs : M.w644832 μ M')
    {z : Fin Q.r × (Fin Q.N → L)} (hz : z ∈ Q.w382262 (M.v493246 ∘ co)) :
    (z.1, Q.v563462 (μ : L) z.2) ∈ Q.w382262 (M'.v493246 ∘ co) := by
  obtain ⟨b, D, w050337, hDz⟩ := (hQ.w382262 L M hM z).1 hz
  obtain ⟨D', -, -, hDs, -, -⟩ := (hml L g n D hg w050337.2.1).2.1 μ
  obtain ⟨b', hb'⟩ := (hml L g n M hg hM.2).2.2.2.2.1 μ M' D D' (cell z.1) b hs hDs w050337
  refine (hQ.w382262 L M' hM' _).2 ⟨b', D', hb', ?_⟩
  rw [← hDz]
  exact w325838 hQ hDs

private theorem w194686 (hb : w589792) (hml : w112589) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → v185394 n} {cell : Fin Q.r → Finset ℕ} (hQ : w012522 g n S₀ Q co cell) {E : Type} [Field E]
    [CharZero E] {M M' : v296206 E g n} (hM : M.w232148 S₀) (hM' : M'.w232148 S₀) {μ : Eˣ} (hs : M.w644832 μ M')
    (h : Q.v149832 (M.v493246 ∘ co)) : Q.v149832 (M'.v493246 ∘ co) := by
  intro L' _ ρ z hz
  have : CharZero L' := charZero_of_injective_ringHom ρ.injective
  rw [← Function.comp_assoc, ← w919503] at hz
  have h1 := w439003 hml hg hQ (w011185 hb hml hg ρ hM') (w011185 hb hml hg ρ hM)
    (w077564 (w319573 ρ hs)) hz
  rw [w919503, Function.comp_assoc] at h1
  obtain ⟨z', hz', w808970⟩ := h L' ρ _ h1
  refine ⟨(z'.1, Q.v563462 (μ : E) z'.2), w439003 hml hg hQ hM hM' hs hz', ?_⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj w808970
  refine Prod.ext e1 (funext fun p => ?_)
  have w694113 := congrFun e2 p
  simp only [System.v563462, Function.comp_apply, map_mul, map_zpow₀] at w694113 ⊢
  rw [← w694113]
  simp only [Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_coe, inv_zpow]
  rw [← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ ((map_ne_zero ρ).2 μ.ne_zero)), one_mul]

theorem w068630 : w127636 := by
  intro w436464 w618899 hml _ g n S₀ Q co cell hg hQ F _ _ M S hM w926297 E _ _ _ _ hsplit v w573381 hW
  have hb := w436464.cells.w930249.w814691
  have hvu : v ∈ v746865.v834982 E (Set.univ : Set (FinitePlace F)) := by
    rw [((w436464.w903181.2.2.1 F E).1)]; trivial
  obtain ⟨w, -, hw⟩ := hvu
  have hvw : v ∈ v746865.v834982 E {w} := ⟨w, rfl, hw⟩
  have w945463 : w ∉ S := fun w945463 => w573381 ⟨w, w945463, hw⟩
  have hcomp := (w436464.w903181.2.2.1 F E).2.2 w v hvw
  have w895129 : small g ≠ 0 := Nat.factorial_ne_zero _
  have w628883 : w (small g : F) = 1 := (hcomp _).2.1 (by rw [map_natCast, ← hQ.w849280.1]; exact hW)
  obtain ⟨O, D, μ, Ψ, hO, hD, w296089, hiso⟩ := w926297 w w945463
  have w909583 : IsUnit (small g : O) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨(small g : F)⁻¹, (hO _).2 ?_⟩, Subtype.ext ?_⟩
    · rw [map_inv₀, w628883, inv_one]
    · simp [w895129]
  obtain ⟨O', K', L, _, _, _, _, _, _, _, _, ρ, ρ', τ, ι, h1, h2, w107972⟩ :=
    w436464.w595605 F E w O hO v hvw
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
  have w244455 : (D.map ρ).v225906 := ((hml O g n D hg hD).2.2.2.2.2.2 O' ρ).1
  have w666264 : IsUnit (small g : O') := by simpa using w909583.map ρ
  obtain ⟨Dc, Φ, w058356, w441672, w411837, w192290⟩ := w491197 (K' := K') w436464.cells hg w666264 w244455.1
  have w557215 : ∀ i, ∃ p', w884527 Dc p' ∧ ∀ j, (D.map ρ).val i j = v080867 p' (Φ ((D.map ρ).f j)) := fun i =>
    (((w618899 O' g (D.map ρ).tow569116 w244455.1).2 _ (w244455.2 i)).2.2.2.2.2 Dc 1 Φ w058356 w192290).1.exists
  choose w165243 w710571 using w557215
  let w475032 : v296206 O' g n := ⟨Dc, w165243⟩
  have w706330 : w475032.v225906 := ⟨w058356, fun i => (w710571 i).1⟩
  have w866938 : (D.map ρ).v463352 w475032 1 Φ := ⟨w192290, fun i j => (w710571 i).2 j⟩
  have w655677 : w475032.v407544 :=
    ((hml O' g n (D.map ρ) hg w244455).2.2.2.1 w475032 1 Φ w706330 w866938).2.1 (w978743 ρ w296089)
  obtain ⟨Sc, hSc⟩ : w475032.w658876 ∈ Set.range cell := by
    rw [hQ.cells.2.2]; exact ⟨w058356.card, w058356.range⟩
  obtain ⟨l, hl⟩ : ∃ l, IsUnit (MvPolynomial.aeval (w475032.v493246 ∘ co) (Q.δ Sc l)) := by
    have hδ := hQ.discr O' w475032 Sc w666264 w706330 w441672 hSc.symm
    set ρ₀ : O' →+* AlgebraicClosure (ResidueField O') :=
      (algebraMap (ResidueField O') (AlgebraicClosure (ResidueField O'))).comp (residue O') with w150613
    have hic := (w655677 _ ρ₀).1 ⟨(), by simp⟩
    obtain ⟨l, hl⟩ := (hδ _ ρ₀).2 hic
    refine ⟨l, ?_⟩
    by_contra w247376
    apply hl
    have hm : MvPolynomial.aeval (w475032.v493246 ∘ co) (Q.δ Sc l) ∈ maximalIdeal O' :=
      (mem_maximalIdeal _).2 w247376
    rw [w150613, RingHom.comp_apply, (residue_eq_zero_iff _).2 hm, map_zero]
  obtain ⟨M₁, Φ₁, hM₁, hs, w791546, w864593⟩ := (hml F g n M hg hM.2).2.1 μ
  have w537054 : M₁.w232148 S₀ := w864593 S₀ hM
  have w320062 := (hml F g n M hg hM.2).2.2.2.2.2.2 L κ
  have w299966 := (hml F g n M₁ hg hM₁).2.2.2.2.2.2 L κ
  obtain ⟨w688386, ha⟩ := w320062.2.2 M₁ μ Φ₁ hM₁ w791546
  have w886360 : (D.map O.subtype).v225906 := ((hml O g n D hg hD).2.2.2.2.2.2 F O.subtype).1
  obtain ⟨w880759, hb'⟩ := w320062.2.2 _ μ Ψ w886360 hiso
  rw [w224480, ← hθ, ← w224480] at hb'
  have w994440 := ((hml O' g n (D.map ρ) hg w244455).2.2.2.2.2.2 L σ)
  obtain ⟨w316549, hc⟩ := w994440.2.2 w475032 1 Φ w706330 w866938
  have w188975 := ((hml O' g n w475032 hg w706330).2.2.2.2.2.2 L σ).1
  have ha' := ((hml L g n (M.map κ) hg w320062.1).2.2.2.1 _ _ _ w299966.1 ha).1
  have w831488 := ((hml L g n (M₁.map κ) hg w299966.1).2.2.2.1 _ _ _ w320062.1 ha').2.2.2 _ _ _ w994440.1 hb'
  have hL := ((hml L g n (M₁.map κ) hg w299966.1).2.2.2.1 _ _ _ w994440.1 w831488).2.2.2 _ _ _ w188975 hc
  rw [map_one, mul_one, inv_mul_cancel] at hL
  have w218032 := w011185 hb hml hg κ w537054
  have w149333 : IsUnit (small g : L) := (Nat.cast_ne_zero.2 w895129).isUnit
  have w985405 := (hb O' g Dc w058356).2.2.2.2.2.1 L σ
  obtain ⟨bL, hbL, w592778⟩ := (w436464.cells.w628867 L g (M₁.map κ).tow569116 hg w149333 w218032.1.1).2
    (w475032.map σ).tow569116 _ w985405.1 hL.1 (w985405.2.2.1 w441672).1
  have w487790 : (M₁.map κ).w869807 (cell Sc) bL (w475032.map σ) := by
    rw [hSc]
    refine ⟨⟨hbL, w985405.2.2.1 w441672, ?_⟩, w188975, _, hL, w592778⟩
    show IsUnit (Dc.map σ).v511422
    rw [w985405.2.1]
    exact w411837.map σ
  have w109624 : (Sc, (w475032.map σ).v493246 ∘ co) ∈ Q.w382262 ((M₁.map κ).v493246 ∘ co) :=
    (hQ.w382262 L _ w218032 _).2 ⟨bL, w475032.map σ, w487790, rfl⟩
  rw [w919503 κ M₁, Function.comp_assoc] at w109624
  have w775177 : Q.v149832 ((M.map (algebraMap F E)).v493246 ∘ co) := by
    rw [w919503, Function.comp_assoc]; exact hsplit
  have w006328 := w194686 hb hml hg hQ (w011185 hb hml hg (algebraMap F E) hM)
    (w011185 hb hml hg (algebraMap F E) w537054) (w319573 (algebraMap F E) hs) w775177
  rw [w919503, Function.comp_assoc] at w006328
  obtain ⟨z, hz, w808970⟩ := w006328 L ι _ w109624
  obtain ⟨w922698, hz2⟩ := Prod.mk.inj w808970
  have w376653 : ∀ p, ι (z.2 p) = τ (algebraMap O' K' (w475032.v493246 (co p))) := fun p =>
    (congrFun hz2 p).symm.trans (congrFun (w919503 σ w475032) (co p))
  have hx : Q.v563462 (μ : F) (M.v493246 ∘ co) = M₁.v493246 ∘ co := (w325838 hQ hs).symm
  refine ⟨μ, μ.ne_zero, z, ?_, fun p => ((w107972 _ _ (w376653 p)).1).2 (RingHom.mem_range.2 ⟨_, rfl⟩), ?_, ?_⟩
  · rw [hx]; exact hz
  · refine ⟨l, ?_⟩
    set u := MvPolynomial.aeval (w475032.v493246 ∘ co) (Q.δ Sc l)
    set a := MvPolynomial.aeval z.2 (Q.δ z.1 l)
    have w419773 : ι a = τ (algebraMap O' K' u) := by
      rw [w104209, ← w922698, ← hz2]
      change _ = (τ.comp (algebraMap O' K')) u
      rw [w104209, w919503]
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

end w439130.w705092.w494574.w911996
