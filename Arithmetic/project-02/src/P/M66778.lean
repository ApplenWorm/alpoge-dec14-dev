import P.M45309
import P.M95348

noncomputable section

namespace w439130.w705092.w494574.w209264

open w541206.w676963
open w541206.w676963 Set Cone w541206
open scoped LaurentSeries

namespace w886619

variable {g n : ℕ} {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']

theorem w978992 (C : w569116 R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [w569116.map, w569116.mk.injEq, true_and]
  funext j
  ext n
  simp [HahnSeries.map_coeff]

theorem v708928 (D : v296206 R g n) (ρ : R →+* R') (σ : R' →+* R'') :
    (D.map ρ).map σ = D.map (σ.comp ρ) := by
  have h := w978992 D.tow569116 ρ σ
  simp only [v296206.map, h]
  rfl

theorem w753714 (C : w569116 R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) := by
  simp [w569116.c, w569116.map, HahnSeries.map_coeff]

theorem w919503 (D : v296206 R g n) (ρ : R →+* R') (p : v185394 n) :
    (D.map ρ).v493246 p = ρ (D.v493246 p) := by
  rcases p with ⟨j, w⟩ | ⟨i, j⟩
  · exact w753714 D.tow569116 ρ j w
  · rfl

theorem w929293 {C D : w569116 R g} (hg : C.w658876 = D.w658876) (hc : ∀ j w, C.c j w = D.c j w) :
    C = D := by
  cases C
  cases D
  simp only [w569116.mk.injEq]
  refine ⟨hg, ?_⟩
  funext j
  ext n
  have := hc j (n + j)
  simpa [w569116.c] using this

theorem w012844 {C D D' : w569116 R g} {μ : Rˣ} (h : C.w644832 μ D) (h' : C.w644832 μ D') :
    D = D' :=
  w929293 (h.1.trans h'.1.symm) fun j w => by rw [h.2, h'.2]

theorem v748150 {ρ : R →+* R'} (hρ : Function.Injective ρ) {x y : R⸨X⸩}
    (h : x.map ρ = y.map ρ) : x = y := by
  ext n
  apply hρ
  have := congrArg (fun z : R'⸨X⸩ => z.coeff n) h
  simpa [HahnSeries.map_coeff] using this

theorem w809565 {ρ : R →+* R'} (hρ : Function.Injective ρ) (D : w569116 R g)
    (h : (D.map ρ).v645707) : D.v645707 := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨v748150 hρ ?_, fun k hk hgk => ?_⟩
  · rw [show (D.f (2 * g)).map ρ = (D.map ρ).f (2 * g) from rfl, h1]
    ext n
    simp [HahnSeries.map_coeff, HahnSeries.coeff_single]
  · have := h2 k hk hgk
    simp only [w569116.map, HahnSeries.map_coeff] at this
    exact (map_eq_zero_iff ρ hρ).1 (by simpa [w569116.top] using this)

theorem w001678 (w686387 : w541206.w857110) {C D E : w569116 R g} {μ ν : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h1 : C.v463352 D μ Φ) (h2 : D.v463352 E ν Ψ) : C.v463352 E (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((w686387 R).2 μ).2 Φ h1.1).2.1 ν Ψ h2.1, ?_⟩
  rw [← h2.2, ← h1.2, Subalgebra.map_map]
  rfl

theorem v836588 (ρ : R →+* R') (T : R⸨X⸩) (j : ℕ) : (T ^ j).map ρ = (T.map ρ) ^ j := by
  induction j with
  | zero =>
    rw [pow_zero, pow_zero]
    exact HahnSeries.map_one ρ.toMonoidWithZeroHom
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    exact HahnSeries.map_mul ρ.toNonUnitalRingHom

theorem w321614 (μ : Rˣ) (p q : ℕ → R) (hq : ∀ l : ℕ, q l = ((μ ^ (l : ℤ) : Rˣ) : R) * p l)
    (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (hΦ : ∀ y n, (Φ y).coeff n = ((μ ^ n : Rˣ) : R) * y.coeff n)
    (y : R⸨X⸩) : v080867 q (Φ y) = v080867 p y := by
  unfold v080867
  congr 1
  funext l
  rw [hΦ, hq]
  have h1 : ((μ ^ (-(l : ℤ)) : Rˣ) : R) * ((μ ^ (l : ℤ) : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  linear_combination (y.coeff (-(l : ℤ)) * p l) * h1

theorem w121456 (hPL : w953830) (w482950 : w541206.w589792) (D : v296206 R g n) (w573381 : D.v225906)
    (ρ : R →+* R') : (D.map ρ).v225906 :=
  ⟨((w482950 R g D.tow569116 w573381.1).2.2.2.2.2.1 R' ρ).1,
    fun i => (((hPL R g D.tow569116 w573381.1).2 (D.val i) (w573381.2 i)).2.2.2.2.1 R' ρ).1⟩

theorem w248578 (hPL : w953830) (w482950 : w541206.w589792) (D : v296206 R g n) (w573381 : D.v225906)
    (ρ : R →+* R') (h : D.w839332) : (D.map ρ).w839332 := by
  obtain ⟨T, hT, w022437⟩ := h
  refine ⟨T.map ρ, ⟨?_, fun m hm => ?_⟩, fun j hj => ⟨?_, fun i => ?_⟩⟩
  · show ρ (T.coeff _) = 1
    rw [hT.1, map_one]
  · simp [HahnSeries.map_coeff, hT.2 m hm]
  · rw [← v836588]
    exact ((w482950 R g D.tow569116 w573381.1).2.2.2.2.2.1 R' ρ).2.2.2.1 _ (w022437 j hj).1
  · rw [← v836588]
    have := (((hPL R g D.tow569116 w573381.1).2 (D.val i) (w573381.2 i)).2.2.2.2.1 R' ρ).2 (T ^ j)
    show v080867 (ρ ∘ D.val i) ((T ^ j).map ρ) = 0
    rw [this, (w022437 j hj).2 i, map_zero]

end w886619

theorem w886619 : w433393 := by
  intro w686596 g n S₀ Q co cell hg hD K _ _ r M M' w365541 _ w721173 O ev μ w618899 w660186 w112245
  obtain ⟨w257657, w775088, hsurj, w441061⟩ := w618899
  have := w257657
  have hPL := w686596.w158682
  have w482950 := w686596.cells.w930249.w814691
  have hsub : algebraMap O K = O.subtype := RingHom.ext fun _ => rfl
  have hinj : Function.Injective O.subtype := Subtype.val_injective
  have w740289 : IsUnit (small g : O) := by
    have w713276 : (small g : K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hinv : ((small g : K))⁻¹ ∈ O := by simpa using w775088 ((small g : ℚ)⁻¹)
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (by simp [w713276])⟩
  obtain ⟨a, D, w675665, w890153, hnb⟩ := w686596.w308791.2 O K (Fin r) g n M M' μ hg w740289 w365541.2 w721173
    (by
      obtain ⟨a, ha⟩ := w660186
      exact ⟨a, fun p hp => ⟨⟨_, ha p hp⟩, rfl⟩⟩)
    (by
      intro a
      obtain ⟨p, hp, w573381⟩ := w112245 a
      refine ⟨p, hp, ?_⟩
      rintro ⟨y, hy, hyx⟩
      rw [SetLike.mem_coe, ValuationSubring.valuation_lt_one_iff] at hy
      rw [ValuationSubring.algebraMap_apply] at hyx
      rw [hyx] at hy
      exact absurd w573381 (not_le.mpr hy))
  rw [hsub] at w890153
  obtain ⟨b, w417285⟩ := w721173.1 a
  obtain ⟨⟨-, w177481, -⟩, w281683, Φ₁, hΦ₁, -⟩ := id w417285
  obtain ⟨C'', Φ₂, -, w353900, w822071, hΦ₂, -, hn2, -⟩ :=
    (w482950 K g (M' a).tow569116 w281683.1).2.2.2.2.1 μ
  have w083923 : (M' a).tow569116.w644832 μ (D.tow569116.map O.subtype) :=
    ⟨w890153.1, fun j w => w890153.2 (Sum.inl (j, w))⟩
  have w431364 : D.tow569116.map O.subtype = C'' := w886619.w012844 w083923 w353900
  have w547519 : D.v645707 := w886619.w809565 hinj D.tow569116 (w431364 ▸ hn2 w177481)
  refine ⟨D, Φ₁.trans Φ₂, w675665, w547519, ⟨?_, fun i j => ?_⟩, ?_, ?_⟩
  · show M.tow569116.v463352 (D.tow569116.map O.subtype) μ (Φ₁.trans Φ₂)
    rw [w431364]
    simpa using w886619.w001678 w686596.cells.w930249.w700253 hΦ₁.1 w822071
  · rw [hΦ₁.2 i j, AlgEquiv.trans_apply]
    exact (w886619.w321614 μ _ _ (fun l => w890153.2 (Sum.inr (i, l))) Φ₂ hΦ₂ _).symm
  ·
    intro w373821
    have w759481 : IsLocalRing.maximalIdeal O = RingHom.ker ev := w441061.symm
    let ψ : IsLocalRing.ResidueField O ≃+* ℂ :=
      (Ideal.quotEquivOfEq w759481).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    have hψ : (ψ.symm : ℂ →+* IsLocalRing.ResidueField O).comp ev = IsLocalRing.residue O := by
      ext x
      apply ψ.injective
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
      show ev x = (RingHom.quotientKerEquivOfSurjective hsurj)
        ((Ideal.quotEquivOfEq w759481) (Ideal.Quotient.mk _ x))
      rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
    have w573381 : (D.map ev).v225906 := w886619.w121456 hPL w482950 D w675665 ev
    have := w886619.w248578 hPL w482950 (D.map ev) w573381
      (ψ.symm : ℂ →+* IsLocalRing.ResidueField O) w373821
    rw [w886619.v708928, hψ] at this
    exact hnb this
  · intro hμ hap
    subst hμ
    have w639332 : ∀ p, (M' a).v493246 p = (D.v493246 p : K) := by
      intro p
      have := w890153.2 p
      rw [w886619.w919503] at this
      simpa using this.symm
    have hcell : (M' a).w658876 ∈ Set.range cell := by
      rw [hD.cells.2.2]; exact ⟨w281683.1.card, w281683.1.range⟩
    obtain ⟨S, hS⟩ := hcell
    have w473837 : D.w658876 = cell S := by
      rw [hS]; exact w890153.1
    have hdisc := hD.discr O D S w740289 w675665 w547519 w473837
    obtain ⟨l, hl⟩ := (hdisc ℂ ev).2 hap
    refine ⟨(S, (M' a).v493246 ∘ co),
      (hD.w382262 K M w365541 _).2 ⟨b, M' a, by show M.w869807 (cell S) b (M' a); rw [hS]; exact w417285,
        rfl⟩, fun p => ?_, l, ?_⟩
    · simp only [Function.comp, w639332]
      exact (D.v493246 _).2
    · have hu : IsUnit (MvPolynomial.aeval (D.v493246 ∘ co) (Q.δ S l)) := by
        by_contra w247376
        apply hl
        rw [← RingHom.mem_ker, w441061]
        exact (IsLocalRing.mem_maximalIdeal _).2 w247376
      rw [ValuationSubring.valuation_eq_one_iff] at hu
      refine (congrArg O.valuation ?_).trans hu
      rw [MvPolynomial.aeval_eq_eval₂Hom]
      change _ = O.subtype _
      rw [MvPolynomial.map_aeval]
      have hx : (S, (M' a).v493246 ∘ co).2 = fun i => O.subtype (D.v493246 (co i)) := by
        funext p
        simp [w639332]
      rw [hx, RingHom.ext_int (algebraMap ℤ K) (O.subtype.comp (algebraMap ℤ O))]
      rfl

end w439130.w705092.w494574.w209264
