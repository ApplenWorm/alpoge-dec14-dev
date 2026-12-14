import P.M31198
import P.M54222

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace w439130.w705092.w541206.w911996

open w439130.w705092.w541206 v476208

variable {g : ℕ}

private theorem w360944 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (C : w569116 R g) {N : ℕ}
    (co : Fin N → ℕ × ℤ) : (C.map ρ).v812463 co = ρ ∘ C.v812463 co :=
  rfl

private theorem v708928 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (ρ : R →+* R')
    (σ : R' →+* R'') (C : w569116 R g) : (C.map ρ).map σ = C.map (σ.comp ρ) := by
  show w569116.mk _ _ = w569116.mk _ _
  congr 1

private theorem v439727 {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    {C D : w569116 R g} (h : C.map ρ = D.map ρ) : C = D := by
  obtain ⟨w250134, w464974⟩ := C
  obtain ⟨w696289, w900527⟩ := D
  have hS : w250134 = w696289 := congrArg w569116.w658876 h
  have hf : w464974 = w900527 := by
    funext j
    ext n
    exact hρ (congrArg (fun E : w569116 R' g => (E.f j).coeff n) h)
  rw [hS, hf]

private theorem v713420 {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) {N : ℕ} (x : Fin N → A)
    (P : MvPolynomial (Fin N) ℤ) : MvPolynomial.aeval (ρ ∘ x) P = ρ (MvPolynomial.aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem w141585 {N : ℕ} {co : Fin N → ℕ × ℤ} (h : Set.range co = w740608 g)
    {P : ℕ × ℤ → Prop} (hP : ∀ i, P (co i)) : ∀ p ∈ w740608 g, P p := by
  intro p hp
  obtain ⟨i, rfl⟩ : p ∈ Set.range co := by rw [h]; exact hp
  exact hP i

private theorem w151885 {R : Type} [CommRing R] {C : w569116 R g} {ι : Type} {δ : ι → R}
    (h : C.w184541 δ) : (C.w184541 fun _ : Unit => (1 : R)) ↔
      ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L), ∃ l, ρ (δ l) ≠ 0 := by
  constructor
  · intro h1 L _ _ ρ
    exact (h L ρ).2 ((h1 L ρ).1 ⟨(), by simp⟩)
  · intro h2 L _ _ ρ
    exact ⟨fun _ => (h L ρ).1 (h2 L ρ), fun _ => ⟨(), by simp⟩⟩

private theorem w268470 {L : Type} [Field L] {C : w569116 L g} {ι : Type} {δ : ι → L}
    (h : C.w184541 δ) : (C.w184541 fun _ : Unit => (1 : L)) ↔ ∃ l, δ l ≠ 0 := by
  rw [w151885 h]
  constructor
  · intro h2
    obtain ⟨l, hl⟩ := h2 (AlgebraicClosure L) (algebraMap L (AlgebraicClosure L))
    exact ⟨l, fun h0 => hl (by rw [h0, map_zero])⟩
  · rintro ⟨l, hl⟩ K _ _ ρ
    exact ⟨l, (map_ne_zero ρ).2 hl⟩

private theorem w699984 {O : Type} [CommRing O] [IsLocalRing O] {C : w569116 O g} {ι : Type}
    {δ : ι → O} (h : C.w184541 δ) : (C.w184541 fun _ : Unit => (1 : O)) ↔ ∃ l, IsUnit (δ l) := by
  rw [w151885 h]
  constructor
  · intro h2
    obtain ⟨l, hl⟩ := h2 (AlgebraicClosure (ResidueField O))
      ((algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O))).comp (residue O))
    refine ⟨l, ?_⟩
    by_contra hu
    apply hl
    rw [RingHom.comp_apply, (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hu), map_zero]
  · rintro ⟨l, hl⟩ K _ _ ρ
    exact ⟨l, (hl.map ρ).ne_zero⟩

private theorem w976866 (cells : v174840) {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (hg : 0 < g)
    {C : w569116 R g} (hs : IsUnit (small g : R)) (hC : C.v225906) {S : Finset ℕ} {b : Fin (2 * g) → R}
    {D : w569116 R g} (h : C.w869807 S b D) : (C.map ρ).w869807 S (ρ ∘ b) (D.map ρ) := by
  obtain ⟨hst, hN, hj⟩ := h
  obtain ⟨-, -, -, -, -, w428092, -⟩ := cells.w930249.w814691 R g D hst.2.1
  refine ⟨((cells.w628867 R g C hg hs hC).1 S b D hst).2.2 R' ρ, (w428092 R' ρ).2.2.1 hN, ?_⟩
  rw [(w428092 R' ρ).2.1]
  exact hj.map ρ

private theorem w211320 (cells : v174840) {L : Type} [Field L] (hg : 0 < g) (hs : IsUnit (small g : L))
    {C : w569116 L g} (hC : C.v225906) : {D : w569116 L g | ∃ S b, C.w869807 S b D}.Finite := by
  obtain ⟨T, hT⟩ := cells.w882456 L (AlgebraicClosure L) g C hg hs hC
  obtain ⟨r, C', w721173⟩ := hT ⊤ fun x _ => Algebra.mem_top
  let σ : (⊤ : Subalgebra L (AlgebraicClosure L)) →+* AlgebraicClosure L :=
    (⊤ : Subalgebra L (AlgebraicClosure L)).val.toRingHom
  refine Set.Finite.of_finite_image ((Set.finite_range fun a => (C' a).map σ).subset ?_)
    fun D _ D' _ h => v439727 (algebraMap L (AlgebraicClosure L)).injective h
  rintro _ ⟨D, ⟨S, b, hD⟩, rfl⟩
  have h := w976866 cells (algebraMap L (AlgebraicClosure L)) hg hs hC hD
  have e : C.map (algebraMap L (AlgebraicClosure L)) =
      (C.map (algebraMap L (⊤ : Subalgebra L (AlgebraicClosure L)))).map σ := by
    rw [v708928]
    rfl
  rw [e] at h
  obtain ⟨a, ha⟩ := w721173.2 (AlgebraicClosure L) σ S _ _ h
  exact ⟨a, ha.symm⟩

private theorem w783074 (cells : v174840) {S₀ : Finset ℕ} {Q : Cone.System} {co : Fin Q.N → ℕ × ℤ}
    {cell : Fin Q.r → Finset ℕ} (hg : 0 < g) (hD : w012522 g S₀ Q co cell) {L : Type} [Field L] [CharZero L]
    {C : w569116 L g} (hC : C.w232148 S₀) (w217862 : Q.v149832 (C.v812463 co)) {L' : Type} [Field L'] (ρ : L →+* L')
    {S : Finset ℕ} {b : Fin (2 * g) → L'} {D : w569116 L' g} (h : (C.map ρ).w869807 S b D) :
    ∃ D' : w569116 L g, (∃ S' b', C.w869807 S' b' D') ∧ D = D'.map ρ := by
  have : CharZero L' := charZero_of_injective_ringHom ρ.injective
  obtain ⟨-, -, -, -, -, w357405, -⟩ := cells.w930249.w814691 L g C hC.1
  have w611728 : (C.map ρ).w232148 S₀ :=
    ⟨(w357405 L' ρ).1, fun j w hw => by show ρ (C.c j w) = 0; rw [hC.2.1 j w hw, map_zero],
      (w357405 L' ρ).2.2.1 hC.2.2.1, hC.2.2.2⟩
  have w675665 : D.v225906 := h.1.2.1
  have w105040 : D.w658876 = S := h.1.2.2.1
  obtain ⟨S', hS'⟩ : S ∈ Set.range cell := by
    rw [hD.cells.2.2]
    exact ⟨w105040 ▸ w675665.card, fun i hi => w675665.range i (w105040 ▸ hi)⟩
  have hz : (S', D.v812463 co) ∈ Q.w382262 ((C.map ρ).v812463 co) :=
    (hD.w382262 L' (C.map ρ) w611728 (S', D.v812463 co)).2 ⟨b, D, by rw [hS']; exact h, rfl⟩
  rw [w360944] at hz
  obtain ⟨z', hz', w808970⟩ := w217862 L' ρ _ hz
  obtain ⟨b', D', w050337, w734129⟩ := (hD.w382262 L C hC z').1 hz'
  refine ⟨D', ⟨_, b', w050337⟩, ?_⟩
  obtain ⟨-, -, -, -, -, w254538, -⟩ := cells.w930249.w814691 L g D' w050337.1.2.1
  have h1 : S' = z'.1 := congrArg Prod.fst w808970
  have h2 : D.v812463 co = ρ ∘ z'.2 := congrArg Prod.snd w808970
  refine v794316.w704909 cells.w930249.w814691 cells.w930249.relation hg w675665 (w254538 L' ρ).1 h.2.1 ((w254538 L' ρ).2.2.1 w050337.2.1) ?_ ?_
  · rw [w105040, ← hS', h1]
    exact w050337.1.2.2.1.symm
  · refine w141585 hD.box.1 fun i => ?_
    have := congrFun h2 i
    rw [← w734129] at this
    exact this

theorem w522341 : w337679 := by
  intro cells g S₀ Q co cell hg hD L _ _
  have hs : IsUnit (small g : L) := (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  have hbl := cells.w930249.w814691
  refine ⟨fun C hC => ⟨?_, ?_, ?_⟩, fun C C' hC hC' hN hN' w473837 w734129 => ?_,
    fun O D S w290170 w675665 hDN w473837 w734129 => ?_⟩
  · have hx := (hD.point L (C.v812463 co)).2 ⟨C, hC, rfl⟩
    have hdisc := hD.discr L C Q.base hs hC.1 hC.2.2.1 (hC.2.2.2.trans hD.cells.1.symm)
    rw [w268470 hdisc]
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  · intro T w941848 w575029
    have w264725 := (cells.w930249.generate L T g C hg w941848 hC.1).2 hC.2.2.1
      (w141585 hD.box.1 w575029)
    obtain ⟨C₀, w573381, w428092, hN, hE⟩ :=
      (hbl L g C hC.1).2.2.2.2.2.2 T T.subtype Subtype.val_injective fun j w => ⟨⟨_, w264725 j w⟩, rfl⟩
    refine ⟨C₀, ⟨w573381, hE hC.2.1, hN hC.2.2.1, ?_⟩, w428092⟩
    rw [← hC.2.2.2, ← w428092]
    rfl
  · intro w217862
    have hfin := w211320 cells hg hs hC.1
    refine ⟨hfin.toFinset.card, fun a => ((hfin.toFinset.equivFin).symm a).1, fun a => ?_, ?_⟩
    · obtain ⟨S, b, w050337⟩ := hfin.mem_toFinset.1 ((hfin.toFinset.equivFin).symm a).2
      exact ⟨b, w050337.1.2.2.1 ▸ w050337⟩
    · intro L' _ ρ S b D h
      obtain ⟨D', hD', rfl⟩ := w783074 cells hg hD hC w217862 ρ h
      refine ⟨hfin.toFinset.equivFin ⟨D', hfin.mem_toFinset.2 hD'⟩, ?_⟩
      simp only [Equiv.symm_apply_apply]
  · exact v794316.w704909 cells.w930249.w814691 cells.w930249.relation hg hC hC' hN hN' w473837 (w141585 hD.box.1 fun i => congrFun w734129 i)
  · have w264725 := (cells.w930249.generate L O.toSubring g D hg w290170 w675665).2 hDN (w141585 hD.box.1 w734129)
    obtain ⟨D₀, w573381, w428092, hN, -⟩ :=
      (hbl L g D w675665).2.2.2.2.2.2 O O.subtype Subtype.val_injective fun j w => ⟨⟨_, w264725 j w⟩, rfl⟩
    refine ⟨D₀, w573381, w428092, ?_⟩
    have w855651 : D₀.w658876 = cell S := by rw [← w473837, ← w428092]; rfl
    rw [w699984 (hD.discr O D₀ S w290170 w573381 (hN hDN) w855651)]
    refine exists_congr fun l => ?_
    rw [← w428092, w360944, v713420, ValuationSubring.valuation_eq_one_iff]
    rfl

end w439130.w705092.w541206.w911996
