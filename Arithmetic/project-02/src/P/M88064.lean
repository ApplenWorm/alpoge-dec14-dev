import P.M30599
import P.M54222

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace w439130.w705092.w494574.w911996

open w439130.w705092.w541206 (w569116 small)

variable {g n : ℕ}

private theorem w919503 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (M : v296206 R g n) :
    (M.map ρ).v493246 = ρ ∘ M.v493246 := by
  funext p
  rcases p with ⟨j, w⟩ | ⟨i, j⟩ <;> rfl

private theorem w409014 {R : Type} [CommRing R] {M M' : v296206 R g n} (h₁ : M.tow569116 = M'.tow569116)
    (h₂ : M.val = M'.val) : M = M' := by
  obtain ⟨C, v⟩ := M
  obtain ⟨C', v'⟩ := M'
  cases h₁
  cases h₂
  rfl

private theorem v713420 {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) {N : ℕ} (x : Fin N → A)
    (P : MvPolynomial (Fin N) ℤ) : MvPolynomial.aeval (ρ ∘ x) P = ρ (MvPolynomial.aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem w319597 {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    (p : ℕ → R) (y : R⸨X⸩) : v080867 (ρ ∘ p) (y.map ρ) = ρ (v080867 p y) := by
  unfold v080867
  refine (finsum_congr fun l => ?_).trans (ρ.toAddMonoidHom.map_finsum_of_injective hρ _).symm
  simp [HahnSeries.map_coeff]

private theorem w843211 {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    {C : w569116 R g} {p : ℕ → R} (h : w884527 (C.map ρ) (ρ ∘ p)) : w884527 C p := by
  obtain ⟨h0, w328243, hmul⟩ := h
  refine ⟨hρ (by rw [map_one]; exact h0), fun j hj => hρ (by rw [map_zero]; exact w328243 j hj), fun a b => hρ ?_⟩
  have hm : (C.f a * C.f b).map ρ = (C.map ρ).f a * (C.map ρ).f b := HahnSeries.map_mul (ρ : R →ₙ+* R')
  rw [map_mul, ← w319597 hρ, hm]
  exact hmul a b

private theorem w141585 {N : ℕ} {co : Fin N → v185394 n} (h : Set.range co = w740608 g n)
    {P : v185394 n → Prop} (hP : ∀ i, P (co i)) : ∀ p ∈ w740608 g n, P p := by
  intro p hp
  obtain ⟨i, rfl⟩ : p ∈ Set.range co := by rw [h]; exact hp
  exact hP i

private theorem w688930 {p : ℕ × ℤ} (hp : p ∈ w541206.w740608 g) : (Sum.inl p : v185394 n) ∈ w740608 g n :=
  Finset.inl_mem_disjSum.2 hp

private theorem w032447 (i : Fin n) {j : ℕ} (hj : j ∈ Set.Icc 1 (4 * g + 1)) :
    (Sum.inr (i, j) : v185394 n) ∈ w740608 g n :=
  Finset.inr_mem_disjSum.2 (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_Icc.2 hj⟩)

private theorem w151885 {R : Type} [CommRing R] {M : v296206 R g n} {ι : Type} {δ : ι → R}
    (h : M.w184541 δ) : (M.w184541 fun _ : Unit => (1 : R)) ↔
      ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L), ∃ l, ρ (δ l) ≠ 0 := by
  constructor
  · intro h1 L _ _ ρ
    exact (h L ρ).2 ((h1 L ρ).1 ⟨(), by simp⟩)
  · intro h2 L _ _ ρ
    exact ⟨fun _ => (h L ρ).1 (h2 L ρ), fun _ => ⟨(), by simp⟩⟩

private theorem w268470 {L : Type} [Field L] {M : v296206 L g n} {ι : Type} {δ : ι → L}
    (h : M.w184541 δ) : (M.w184541 fun _ : Unit => (1 : L)) ↔ ∃ l, δ l ≠ 0 := by
  rw [w151885 h]
  constructor
  · intro h2
    obtain ⟨l, hl⟩ := h2 (AlgebraicClosure L) (algebraMap L (AlgebraicClosure L))
    exact ⟨l, fun h0 => hl (by rw [h0, map_zero])⟩
  · rintro ⟨l, hl⟩ K _ _ ρ
    exact ⟨l, (map_ne_zero ρ).2 hl⟩

private theorem w699984 {O : Type} [CommRing O] [IsLocalRing O] {M : v296206 O g n} {ι : Type}
    {δ : ι → O} (h : M.w184541 δ) : (M.w184541 fun _ : Unit => (1 : O)) ↔ ∃ l, IsUnit (δ l) := by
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

private theorem w916945 (cells : w541206.v476208.v174840) (w158682 : w953830) (hg : 0 < g) {L : Type} [Field L]
    [CharZero L] {M M' : v296206 L g n} (hM : M.v225906) (hM' : M'.v225906) (hN : M.v645707) (hN' : M'.v645707)
    (w473837 : M.w658876 = M'.w658876) (w046396 : ∀ p ∈ w740608 g n, M.v493246 p = M'.v493246 p) : M = M' := by
  have hc : M.tow569116 = M'.tow569116 :=
    w541206.w911996.v794316.w704909 cells.w930249.w814691 cells.w930249.relation hg hM.1 hM'.1 hN hN'
      w473837 fun p hp => w046396 (Sum.inl p) (w688930 hp)
  refine w409014 hc (funext fun i => ?_)
  obtain ⟨-, w557215⟩ := w158682 L g M.tow569116 hM.1
  have hp' : w884527 M.tow569116 (M'.val i) := by rw [hc]; exact hM'.2 i
  exact ((w557215 (M.val i) (hM.2 i)).2.2.1 (M'.val i) hp' fun j hj =>
    (w046396 (Sum.inr (i, j)) (w032447 i hj)).symm).symm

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

private theorem w976866 (cells : w541206.v476208.v174840) {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R')
    (hg : 0 < g) {C : w569116 R g} (hs : IsUnit (small g : R)) (hC : C.v225906) {S : Finset ℕ} {b : Fin (2 * g) → R}
    {D : w569116 R g} (h : C.w869807 S b D) : (C.map ρ).w869807 S (ρ ∘ b) (D.map ρ) := by
  obtain ⟨hst, hN, hj⟩ := h
  obtain ⟨-, -, -, -, -, w428092, -⟩ := cells.w930249.w814691 R g D hst.2.1
  refine ⟨((cells.w628867 R g C hg hs hC).1 S b D hst).2.2 R' ρ, (w428092 R' ρ).2.2.1 hN, ?_⟩
  rw [(w428092 R' ρ).2.1]
  exact hj.map ρ

private theorem w211320 (cells : w541206.v476208.v174840) {L : Type} [Field L] (hg : 0 < g)
    (hs : IsUnit (small g : L)) {C : w569116 L g} (hC : C.v225906) : {D : w569116 L g | ∃ S b, C.w869807 S b D}.Finite := by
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

private theorem w725600 (cells : w541206.v476208.v174840) (w158682 : w953830) {L : Type} [Field L]
    (hg : 0 < g) (hs : IsUnit (small g : L)) {M : v296206 L g n} (hM : M.v225906) :
    {D : v296206 L g n | ∃ S b, M.w869807 S b D}.Finite := by
  refine Set.Finite.of_finite_image (f := v296206.tow569116) ((w211320 cells hg hs hM.1).subset ?_) ?_
  · rintro _ ⟨D, ⟨S, b, hD⟩, rfl⟩
    exact ⟨S, b, hD.1⟩
  · rintro D₁ ⟨S₁, b₁, h₁⟩ D₂ ⟨S₂, b₂, h₂⟩ hc
    obtain ⟨Φ₁, hΦ₁, -⟩ := h₁.2.2
    obtain ⟨Φ₂, hΦ₂, -⟩ := h₂.2.2
    have w040647 : M.tow569116.v463352 D₁.tow569116 1 Φ₂ := by rw [hc]; exact hΦ₂.1
    have hΦ : Φ₁ = Φ₂ := (cells.w793905 L g M.tow569116 1 hM.1).1 D₁.tow569116 Φ₁ Φ₂ hg hs.ne_zero hΦ₁.1 w040647
    subst hΦ
    refine w409014 hc (funext fun i => ?_)
    obtain ⟨-, w557215⟩ := w158682 L g M.tow569116 hM.1
    have hp₂ : w884527 D₁.tow569116 (D₂.val i) := by rw [hc]; exact h₂.2.1.2 i
    exact ((w557215 (M.val i) (hM.2 i)).2.2.2.2.2 D₁.tow569116 1 Φ₁ h₁.2.1.1 hΦ₁.1).1.unique
      ⟨h₁.2.1.2 i, hΦ₁.2 i⟩ ⟨hp₂, hΦ₂.2 i⟩

private theorem w783074 (cells : w541206.v476208.v174840) (w158682 : w953830) (w284780 : w112589)
    {S₀ : Finset ℕ} {Q : Cone.System} {co : Fin Q.N → v185394 n} {cell : Fin Q.r → Finset ℕ} (hg : 0 < g)
    (hD : w012522 g n S₀ Q co cell) {L : Type} [Field L] [CharZero L] {M : v296206 L g n} (hM : M.w232148 S₀)
    (w217862 : Q.v149832 (M.v493246 ∘ co)) {L' : Type} [Field L'] (ρ : L →+* L') {S : Finset ℕ} {b : Fin (2 * g) → L'}
    {D : v296206 L' g n} (h : (M.map ρ).w869807 S b D) :
    ∃ D' : v296206 L g n, (∃ S' b', M.w869807 S' b' D') ∧ D = D'.map ρ := by
  have : CharZero L' := charZero_of_injective_ringHom ρ.injective
  obtain ⟨-, -, -, -, -, w357405, -⟩ := cells.w930249.w814691 L g M.tow569116 hM.1.1
  have w527056 : (M.map ρ).w232148 S₀ :=
    ⟨⟨(w357405 L' ρ).1, fun j w hw => by show ρ (M.c j w) = 0; rw [hM.1.2.1 j w hw, map_zero],
      (w357405 L' ρ).2.2.1 hM.1.2.2.1, hM.1.2.2.2⟩, ((w284780 L g n M hg hM.2).2.2.2.2.2.2 L' ρ).1⟩
  have w675665 : D.v225906 := h.2.1
  have w105040 : D.w658876 = S := h.1.1.2.2.1
  obtain ⟨S', hS'⟩ : S ∈ Set.range cell := by
    rw [hD.cells.2.2]
    exact ⟨w105040 ▸ w675665.1.card, fun i hi => w675665.1.range i (w105040 ▸ hi)⟩
  have hz : (S', D.v493246 ∘ co) ∈ Q.w382262 ((M.map ρ).v493246 ∘ co) :=
    (hD.w382262 L' (M.map ρ) w527056 (S', D.v493246 ∘ co)).2
      ⟨b, D, show (M.map ρ).w869807 (cell S') b D by rw [hS']; exact h, rfl⟩
  rw [w919503] at hz
  obtain ⟨z', hz', w808970⟩ := w217862 L' ρ _ hz
  obtain ⟨b', D', w050337, w734129⟩ := (hD.w382262 L M hM z').1 hz'
  refine ⟨D', ⟨_, b', w050337⟩, ?_⟩
  obtain ⟨-, -, -, -, -, w254538, -⟩ := cells.w930249.w814691 L g D'.tow569116 w050337.2.1.1
  have h1 : S' = z'.1 := congrArg Prod.fst w808970
  have h2 : D.v493246 ∘ co = ρ ∘ z'.2 := congrArg Prod.snd w808970
  refine w916945 cells w158682 hg w675665 ((w284780 L g n D' hg w050337.2.1).2.2.2.2.2.2 L' ρ).1 h.1.2.1
    ((w254538 L' ρ).2.2.1 w050337.1.2.1) ?_ ?_
  · show D.w658876 = D'.w658876
    rw [w105040, ← hS', h1]
    exact w050337.1.1.2.2.1.symm
  · refine w141585 hD.box.1 fun i => ?_
    have := congrFun h2 i
    rw [← w734129] at this
    rw [w919503]
    exact this

theorem w085463 : w566720 := by
  intro w436464 w158682 w284780 g n S₀ Q co cell hg hD L _ _
  have cells := w436464.cells
  have hs : IsUnit (small g : L) := (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  have hbl := cells.w930249.w814691
  refine ⟨fun M hM => ⟨?_, ?_, ?_⟩, fun M M' hM hM' hN hN' w473837 w734129 => ?_,
    fun O D S w290170 w675665 hDN w473837 w734129 => ?_⟩
  · have hx := (hD.point L (M.v493246 ∘ co)).2 ⟨M, hM, rfl⟩
    have hdisc := hD.discr L M Q.base hs hM.2 hM.1.2.2.1 (hM.1.2.2.2.trans hD.cells.1.symm)
    show _ ↔ M.w184541 fun _ : Unit => (1 : L)
    rw [w268470 hdisc]
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  · intro T w941848 w575029
    have w023342 := w141585 (P := fun p => M.v493246 p ∈ T) hD.box.1 w575029
    have w264725 := (cells.w930249.generate L T g M.tow569116 hg w941848 hM.1.1).2 hM.1.2.2.1
      fun p hp => w023342 _ (w688930 hp)
    have w107972 : ∀ i j, M.val i j ∈ T := fun i =>
      ((w158682 L g M.tow569116 hM.1.1).2 (M.val i) (hM.2.2 i)).2.2.2.1 T w264725 fun j hj => w023342 _ (w032447 i hj)
    obtain ⟨C₀, w573381, w428092, hN, hE⟩ :=
      (hbl L g M.tow569116 hM.1.1).2.2.2.2.2.2 T T.subtype Subtype.val_injective fun j w => ⟨⟨_, w264725 j w⟩, rfl⟩
    let M₀ : v296206 T g n := ⟨C₀, fun i j => ⟨M.val i j, w107972 i j⟩⟩
    have w917034 : M₀.map T.subtype = M := w409014 w428092 rfl
    refine ⟨M₀, ⟨⟨w573381, hE hM.1.2.1, hN hM.1.2.2.1, ?_⟩, w573381, fun i => w843211 (ρ := T.subtype) Subtype.val_injective ?_⟩, w917034⟩
    · rw [← hM.1.2.2.2, ← w428092]
      rfl
    · rw [w428092]
      exact hM.2.2 i
  · intro w217862
    have hfin := w725600 cells w158682 hg hs hM.2
    refine ⟨hfin.toFinset.card, fun a => ((hfin.toFinset.equivFin).symm a).1, fun a => ?_, ?_⟩
    · obtain ⟨S, b, w050337⟩ := hfin.mem_toFinset.1 ((hfin.toFinset.equivFin).symm a).2
      exact ⟨b, w050337.1.1.2.2.1 ▸ w050337⟩
    · intro L' _ ρ S b D h
      obtain ⟨D', hD', rfl⟩ := w783074 cells w158682 w284780 hg hD hM w217862 ρ h
      refine ⟨hfin.toFinset.equivFin ⟨D', hfin.mem_toFinset.2 hD'⟩, ?_⟩
      simp only [Equiv.symm_apply_apply]
  · exact w916945 cells w158682 hg hM hM' hN hN' w473837
      (w141585 hD.box.1 fun i => congrFun w734129 i)
  · have w023342 := w141585 (P := fun p => D.v493246 p ∈ O) hD.box.1 w734129
    have w264725 := (cells.w930249.generate L O.toSubring g D.tow569116 hg w290170 w675665.1).2 hDN
      fun p hp => w023342 _ (w688930 hp)
    have w107972 : ∀ i j, D.val i j ∈ O := fun i =>
      ((w158682 L g D.tow569116 w675665.1).2 (D.val i) (w675665.2 i)).2.2.2.1 O.toSubring w264725
        fun j hj => w023342 _ (w032447 i hj)
    obtain ⟨D₀, w573381, w428092, hN, -⟩ :=
      (hbl L g D.tow569116 w675665.1).2.2.2.2.2.2 O O.subtype Subtype.val_injective fun j w => ⟨⟨_, w264725 j w⟩, rfl⟩
    let D₁ : v296206 O g n := ⟨D₀, fun i j => ⟨D.val i j, w107972 i j⟩⟩
    have w939051 : D₁.map O.subtype = D := w409014 w428092 rfl
    have hv₁ : D₁.v225906 := ⟨w573381, fun i => w843211 (ρ := O.subtype) Subtype.val_injective (by rw [w428092]; exact w675665.2 i)⟩
    refine ⟨D₁, hv₁, w939051, ?_⟩
    have w757150 : D₁.w658876 = cell S := by rw [← w473837, ← w428092]; rfl
    show _ ↔ D₁.w184541 fun _ : Unit => (1 : O)
    rw [w699984 (hD.discr O D₁ S w290170 hv₁ (hN hDN) w757150)]
    refine exists_congr fun l => ?_
    rw [← w939051, w919503, Function.comp_assoc, v713420, ValuationSubring.valuation_eq_one_iff]
    rfl

end w439130.w705092.w494574.w911996
