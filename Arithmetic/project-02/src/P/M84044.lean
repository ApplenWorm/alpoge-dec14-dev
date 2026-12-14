import P.M45309
import P.M40155

noncomputable section

namespace w439130.w705092.w541206.w676963

open v476208 (v174840)
open w823593 (w335791 w961126)
open v476208 (v174840)
open w823593 (w335791 w961126)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace w260165

variable {g : ℕ} {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']

theorem v708928 (C : w569116 R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [w569116.map, w569116.mk.injEq, true_and]
  funext j
  ext n
  simp [HahnSeries.map_coeff]

theorem w753714 (C : w569116 R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) := by
  simp [w569116.c, w569116.map, HahnSeries.map_coeff]

theorem w929293 {C D : w569116 R g} (hg : C.w658876 = D.w658876) (hc : ∀ j w, C.c j w = D.c j w) : C = D := by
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

theorem v748150 {ρ : R →+* R'} (hρ : Function.Injective ρ) {x y : R⸨X⸩} (h : x.map ρ = y.map ρ) :
    x = y := by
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

theorem w001678 (w686387 : w857110) {C D E : w569116 R g} {μ ν : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h1 : C.v463352 D μ Φ) (h2 : D.v463352 E ν Ψ) : C.v463352 E (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((w686387 R).2 μ).2 Φ h1.1).2.1 ν Ψ h2.1, ?_⟩
  rw [← h2.2, ← h1.2, Subalgebra.map_map]
  rfl

end w260165

theorem w260165 : w578299 := by
  intro cells g S₀ Q co cell hg hD K _ _ r C C' w365541 _ w721173 O ev μ w618899 w660186 w112245
  obtain ⟨w257657, w775088, hsurj, w441061⟩ := w618899
  have := w257657
  have hsub : algebraMap O K = O.subtype := RingHom.ext fun _ => rfl
  have hinj : Function.Injective (algebraMap O K) := by
    rw [hsub]; exact Subtype.val_injective
  have w740289 : IsUnit (small g : O) := by
    have w713276 : (small g : K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hinv : ((small g : K))⁻¹ ∈ O := by simpa using w775088 ((small g : ℚ)⁻¹)
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (by simp [w713276])⟩
  obtain ⟨a, D, w675665, w890153, hnb⟩ := cells.w814347 O K (Fin r) g C C' μ hg w740289 w365541.1 w721173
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
  obtain ⟨b, w417285⟩ := w721173.1 a
  obtain ⟨⟨-, w553929, -, Φ₁, hΦ₁, -⟩, w177481, -⟩ := id w417285
  obtain ⟨C'', Φ₂, -, w353900, w822071, -, -, hn2, -⟩ :=
    (cells.w930249.w814691 K g (C' a) w553929).2.2.2.2.1 μ
  have w431364 : D.map (algebraMap O K) = C'' := w260165.w012844 w890153 w353900
  have w547519 : D.v645707 := w260165.w809565 hinj D (w431364 ▸ hn2 w177481)
  refine ⟨D, Φ₁.trans Φ₂, w675665, w547519, ?_, ?_, ?_⟩
  · rw [← hsub, w431364]
    simpa using w260165.w001678 cells.w930249.w700253 hΦ₁ w822071
  ·
    intro w373821
    have w759481 : maximalIdeal O = RingHom.ker ev := w441061.symm
    let ψ : ResidueField O ≃+* ℂ :=
      (Ideal.quotEquivOfEq w759481).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    have hψ : (ψ.symm : ℂ →+* ResidueField O).comp ev = residue O := by
      ext x
      apply ψ.injective
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
      show ev x = (RingHom.quotientKerEquivOfSurjective hsurj)
        ((Ideal.quotEquivOfEq w759481) (Ideal.Quotient.mk _ x))
      rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
    have w573381 : (D.map ev).v225906 := ((cells.w930249.w814691 O g D w675665).2.2.2.2.2.1 ℂ ev).1
    have := (cells.w634955 ℂ g (D.map ev) hg w573381).2.2.2 (ResidueField O) ψ.symm w373821
    rw [w260165.v708928, hψ] at this
    exact hnb this
  · intro hμ hic
    subst hμ
    have w639332 : ∀ j w, (C' a).c j w = (D.c j w : K) := by
      intro j w
      have := w890153.2 j w
      rw [w260165.w753714, ValuationSubring.algebraMap_apply] at this
      simpa using this.symm
    have hcell : (C' a).w658876 ∈ Set.range cell := by
      rw [hD.cells.2.2]; exact ⟨w553929.card, w553929.range⟩
    obtain ⟨S, hS⟩ := hcell
    have w473837 : D.w658876 = cell S := by
      rw [hS]; exact w890153.1
    have hdisc := hD.discr O D S w740289 w675665 w547519 w473837
    obtain ⟨l, hl⟩ := (hdisc ℂ ev).2 hic
    refine ⟨(S, (C' a).v812463 co),
      (hD.w382262 K C w365541 _).2 ⟨b, C' a, by rw [hS]; exact w417285, rfl⟩,
      fun p => ?_, l, ?_⟩
    · simp only [w569116.v812463, w639332]
      exact (D.c _ _).2
    · have hu : IsUnit (MvPolynomial.aeval (D.v812463 co) (Q.δ S l)) := by
        by_contra w247376
        apply hl
        rw [← RingHom.mem_ker, w441061]
        exact (IsLocalRing.mem_maximalIdeal _).2 w247376
      rw [ValuationSubring.valuation_eq_one_iff] at hu
      refine (congrArg O.valuation ?_).trans hu
      rw [MvPolynomial.aeval_eq_eval₂Hom]
      change _ = O.subtype _
      rw [MvPolynomial.map_aeval]
      have hx : (S, (C' a).v812463 co).2 = fun i => O.subtype (D.v812463 co i) := by
        funext p
        simp [w569116.v812463, w639332]
      rw [hx, RingHom.ext_int (algebraMap ℤ K) (O.subtype.comp (algebraMap ℤ O))]

end w439130.w705092.w541206.w676963
