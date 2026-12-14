import P.M45309
import P.M95348

noncomputable section

namespace w439130.w705092.w494574.w209264

open w541206.w676963
open w541206.w676963 Set Cone w541206
open scoped LaurentSeries

namespace w564803

theorem w266864 {R : Type} [CommRing R] {g : ℕ} (C : w569116 R g) :
    C.map (RingHom.id R) = C := by
  cases C with
  | mk w658876 f =>
    simp only [w569116.map, w569116.mk.injEq, true_and]
    funext j
    ext n
    rfl

theorem v776495 {R : Type} [CommRing R] {g n : ℕ} (M : v296206 R g n) :
    M.map (RingHom.id R) = M := by
  show (⟨M.tow569116.map (RingHom.id R), fun i => (RingHom.id R) ∘ M.val i⟩ : v296206 R g n) = M
  rw [w266864]
  rfl

theorem w919503 {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (M : v296206 R g n)
    (ρ : R →+* R') : (M.map ρ).v493246 = ρ ∘ M.v493246 := by
  funext p
  cases p <;> rfl

theorem w827457 (cells : w541206.v476208.v174840) {K R' : Type} [Field K] [CommRing R'] {g : ℕ}
    {S₀ : Finset ℕ} (C : w569116 K g) (hC : C.w232148 S₀) (ρ : K →+* R') : (C.map ρ).w232148 S₀ := by
  have hm := ((cells.w930249.w814691 K g C hC.1).2.2.2.2.2.1 R' ρ)
  refine ⟨hm.1, ?_, hm.2.2.1 hC.2.2.1, hC.2.2.2⟩
  intro j w hw
  show ρ (C.c j w) = 0
  rw [hC.2.1 j w hw, map_zero]

theorem w748343 {K : Type} [Field K] [CharZero K] (g : ℕ) : IsUnit (small g : K) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem w011185 (w686596 : w265654) (w156470 : w095411) {K R' : Type} [Field K] [CommRing R']
    {g n : ℕ} {S₀ : Finset ℕ} (hg : 0 < g) (hs : IsUnit (small g : K)) (M : v296206 K g n)
    (hM : M.w232148 S₀) (ρ : K →+* R') : (M.map ρ).w232148 S₀ :=
  ⟨w827457 w686596.cells M.tow569116 hM.1 ρ, (w156470 g n K R' (Fin 1) ρ M hg hs hM.2).1⟩

theorem w485366 (cells : w541206.v476208.v174840) {K : Type} [Field K] {g : ℕ} (C D : w569116 K g)
    (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (h : C.v463352 D 1 Φ) : D.v463352 C 1⁻¹ Φ.symm := by
  refine ⟨(((cells.w930249.w700253 K).2 1).2 Φ h.1).1, ?_⟩
  rw [← h.2, Subalgebra.map_map]
  have : ((Φ.symm : K⸨X⸩ →ₐ[K] K⸨X⸩).comp (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩)) = AlgHom.id K K⸨X⸩ :=
    AlgEquiv.symm_comp Φ
  rw [this, Subalgebra.map_id]

theorem w891540 {R : Type} [CommRing R] {g : ℕ} (C : w569116 R g) : C.v463352 C 1 AlgEquiv.refl := by
  refine ⟨fun k y hy => ⟨fun m hm => by simpa using hy m hm, by simp⟩, ?_⟩
  rw [AlgEquiv.refl_toAlgHom, Subalgebra.map_id]

theorem w870819 (w686596 : w265654) {K : Type} [Field K] {g n : ℕ} {S₀ : Finset ℕ} (hg : 0 < g)
    (hs : IsUnit (small g : K)) (M : v296206 K g n) (hM : M.w232148 S₀) : M.w869807 M.w658876 0 M := by
  have w044520 : (AlgEquiv.refl : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (M.v688623 (0 : Fin (2 * g) → K)) =
      HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 := by
    simp only [AlgEquiv.coe_refl, id, w569116.v688623, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
      add_zero]
    exact hM.1.2.2.1.1
  refine ⟨⟨⟨fun _ _ => rfl, hM.1.1, rfl, AlgEquiv.refl, w891540 M.tow569116, w044520⟩, hM.1.2.2.1,
    (w686596.cells.normalForm K g M.tow569116 hg hs hM.1.1 hM.1.2.1).1⟩, hM.2, AlgEquiv.refl,
    ⟨w891540 M.tow569116, fun i j => ?_⟩, w044520⟩
  rw [AlgEquiv.coe_refl, id]
  exact (((w686596.w158682 K g M.tow569116 hM.1.1).2 (M.val i) (hM.2.2 i)).2.1 j).symm

end w564803

theorem w564803 : w799846 := by
  intro w686596 w156470 g n S₀ Q co cell hg w147444 K _ _ r M M' w819823 hP w285604
  have hsK : IsUnit (small g : K) := w564803.w748343 g
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L' _ ρ z hz
    have : CharZero L' := charZero_of_injective_ringHom ρ.injective
    have hx : ρ ∘ (M.v493246 ∘ co) = (M.map ρ).v493246 ∘ co := by
      rw [w564803.w919503, Function.comp_assoc]
    rw [hx] at hz
    obtain ⟨b, D, hS, hD⟩ := (w147444.w382262 L' (M.map ρ)
      (w564803.w011185 w686596 w156470 hg hsK M w819823 ρ) z).1 hz
    obtain ⟨a, ha⟩ := w285604.2 L' ρ (cell z.1) b D hS
    subst ha
    obtain ⟨b', hb'⟩ := w285604.1 a
    have w328243 : (M' a).w658876 = cell z.1 := hS.1.1.2.2.1
    refine ⟨(z.1, (M' a).v493246 ∘ co), ?_, ?_⟩
    · refine (w147444.w382262 K M w819823 _).2 ⟨b', M' a, ?_, rfl⟩
      show M.w869807 (cell z.1) b' (M' a)
      rw [← w328243]
      exact hb'
    · refine Prod.ext rfl ?_
      show z.2 = ρ ∘ ((M' a).v493246 ∘ co)
      rw [← hD, w564803.w919503, Function.comp_assoc]
  · obtain ⟨a, -⟩ := w285604.2 K (RingHom.id K) M.w658876 0 M (by
      rw [w564803.v776495]
      exact w564803.w870819 w686596 hg hsK M w819823)
    exact a.pos
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨b, D, hS, hD⟩ := (w147444.w382262 K M w819823 z).1 hz
      obtain ⟨a, ha⟩ := w285604.2 K (RingHom.id K) (cell z.1) b D
        (by rw [w564803.v776495]; exact hS)
      exact ⟨a, by rw [← hD, ha, w564803.v776495]⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := w285604.1 a
      have hcell : w147810 g (M' a).w658876 := ⟨hb.1.1.2.1.card, hb.1.1.2.1.range⟩
      obtain ⟨S, hS⟩ : (M' a).w658876 ∈ Set.range cell := by
        rw [w147444.cells.2.2]
        exact hcell
      refine ⟨(S, (M' a).v493246 ∘ co), (w147444.w382262 K M w819823 _).2 ⟨b, M' a, ?_, rfl⟩, rfl⟩
      show M.w869807 (cell S) b (M' a)
      rw [hS]
      exact hb
  · intro a
    by_contra w713276
    push Not at w713276
    obtain ⟨b, ⟨⟨-, hVc, -, Φ, w668883, -⟩, hN, -⟩, -, -⟩ := w285604.1 a
    have hne' : ∀ p ∈ w541206.w767092 g, (M' a).c p.1 p.2 = 0 := fun p hp =>
      w713276 (Sum.inl p) (Finset.inl_mem_disjSum.2 hp)
    have w641540 : (M' a).tow569116.w839332 :=
      (w686596.cells.w634955 K g (M' a).tow569116 hg hVc).2.1 hsK.ne_zero hN hne'
    have w967068 : M.tow569116.w839332 := (w686596.cells.w634955 K g (M' a).tow569116 hg hVc).2.2.1 M.tow569116
      _ _ (w564803.w485366 w686596.cells M.tow569116 (M' a).tow569116 Φ w668883) w641540
    let ι := algebraMap K (AlgebraicClosure K)
    have w697534 : (M.map ι).tow569116.w839332 :=
      (w686596.cells.w634955 K g M.tow569116 hg w819823.1.1).2.2.2 _ ι w967068
    have w913949 := w564803.w011185 w686596 w156470 hg hsK M w819823 ι
    have hnot := (w686596.cells.w634955 _ g (M.map ι).tow569116 hg w913949.1.1).1 w697534
    have w473837 : (M.map ι).w658876 = cell Q.base := by
      rw [w147444.cells.1]
      exact w913949.1.2.2.2
    have hdisc := w147444.discr (AlgebraicClosure K) (M.map ι) Q.base
      (w564803.w748343 g) w913949.2 w913949.1.2.2.1 w473837
    obtain ⟨l, hl⟩ := hP.2
    have hic := (hdisc (AlgebraicClosure K) (RingHom.id _)).1 ⟨l, by
      show MvPolynomial.aeval ((M.map (algebraMap K (AlgebraicClosure K))).v493246 ∘ co)
        (Q.δ Q.base l) ≠ 0
      rw [w564803.w919503, Function.comp_assoc, MvPolynomial.aeval_algebraMap_apply]
      exact (map_ne_zero ι).2 hl⟩
    rw [w564803.v776495] at hic
    exact hnot hic.1

end w439130.w705092.w494574.w209264
