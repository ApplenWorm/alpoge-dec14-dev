import P.M27209
import P.M25736
import P.M67448

noncomputable section

namespace w439130.w893729.w133511

open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain w285463

theorem v392561 {F : Type} [Field F] (C : w285463 F) (O : ValuationSubring F) [IsNoetherianRing O]
    (h : w459834 C O 0) : C.v718286 O := by
  obtain ⟨𝒳, _, t, i, hp, -, hb, -, hn⟩ := h
  have : LocallyOfFinitePresentation t := LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance
  refine ⟨𝒳, t, i, Scheme.Hom.smoothLocus_eq_top_iff.1 (eq_top_iff.2 fun y _ => by_contra fun c => ?_), hp, hb⟩
  have h0 := hn (𝒳.residueField y) (𝒳.fromSpecResidueField y ≫ t)
  rw [Nat.cast_zero, nonpos_iff_eq_zero, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem] at h0
  refine h0 (𝒳.fromSpecResidueField y) ⟨rfl, fun d => c ?_⟩
  have e := 𝒳.fromSpecResidueField_apply y (IsLocalRing.closedPoint _)
  exact e ▸ (Scheme.Hom.mem_smoothLocus.2 d)

variable {F : Type} [Field F] [NumberField F] (C : w285463 F)

theorem v254817 (l : HeightOneSpectrum (𝓞 F)) : (l.valuation F).valuationSubring ≠ ⊤ := fun h => by
  obtain ⟨π, hπ⟩ := l.valuation_exists_uniformizer F
  have : l.valuation F π⁻¹ ≤ 1 := (h ▸ ValuationSubring.mem_top _ : π⁻¹ ∈ (l.valuation F).valuationSubring)
  rw [map_inv₀, hπ, ← WithZero.exp_neg, ← WithZero.exp_zero, WithZero.exp_le_exp] at this
  omega

theorem w820286 (b : w625153) : {l : HeightOneSpectrum (𝓞 F) |
    ¬C.v718286 (l.valuation F).valuationSubring}.Finite := by
  have hK := (b.words' F C).1
  obtain ⟨φ, hφ, -⟩ := id hK.1
  have w018247 : φ ≠ 0 := fun h => hφ (h ▸ isAlgebraic_zero)
  have tr : ∀ ψ ∈ ({φ, φ⁻¹} : Set C.field), Transcendental F ψ := by
    rintro _ (rfl | rfl)
    exacts [hφ, fun h => hφ (IsAlgebraic.inv_iff.1 h)]
  have fin := (b.w572472 F C.field hK.1).1
  choose c hc h using fun ψ : ({φ, φ⁻¹} : Set C.field) =>
    have := fin _ (tr ψ ψ.2)
    have := (b.w957077 F C.field hK.1 _ (b.w238180 F C.field hK.1 ψ (tr ψ ψ.2)).1.1).1
    w795695 (𝓞 F) F (tr ψ ψ.2)
  refine (Set.finite_iUnion fun ψ => Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.2 (hc ψ))).subset
    fun l hl => by_contra fun n => hl ?_
  rw [← l.valuationSubringAtPrime_eq_valuationSubring]
  set O := l.valuationSubringAtPrime F
  have : IsScalarTower (𝓞 F) O C.field := .of_algebraMap_eq fun _ => rfl
  have := IsLocalization.isNoetherianRing l.asIdeal.primeCompl O inferInstance
  obtain ⟨G⟩ := b.w113344 O C.field φ w018247
  obtain ⟨hp, hs⟩ := b.w387956 O C.field φ G w018247
  obtain ⟨G', i', hb⟩ := b.w996662 F C.field O φ G w018247
  obtain ⟨C', e, he, ⟨f⟩, -⟩ := b.w567347 F C.field φ G' hK hφ
  obtain ⟨e', w681963⟩ := (b.w258737 F C C').2 ⟨f.symm⟩
  refine ⟨G.X, G.t, e'.hom ≫ e.hom ≫ i', hs fun ψ hψ => ?_, hp fun ψ hψ => ?_, ?_⟩
  · have := fin _ (tr ψ hψ)
    exact ⟨h ⟨ψ, hψ⟩ O l.asIdeal.primeCompl fun m => n (Set.mem_iUnion.2 ⟨⟨ψ, hψ⟩, Ideal.dvd_span_singleton.2 m⟩),
      v297793 O F (tr ψ hψ)⟩
  · have := fin _ (tr ψ hψ)
    exact v327114 O F (tr ψ hψ)
  · have sq : IsPullback (e'.hom ≫ e.hom) C.hom G'.t (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Category.assoc, he, w681963]⟩
    simpa using sq.paste_horiz hb

theorem w184962 (l : HeightOneSpectrum (𝓞 F)) :
    v259673 C l = ⊤ ∨ ∃ ν, w459834 C (l.valuation F).valuationSubring ν ∧ v259673 C l = ν := by
  classical
  by_cases h : ∃ ν, w459834 C (l.valuation F).valuationSubring ν
  · exact Or.inr ⟨_, Nat.find_spec h, le_antisymm (iInf₂_le _ (Nat.find_spec h))
      (le_iInf₂ fun ν hν => Nat.cast_le.2 (Nat.find_min' h hν))⟩
  · exact Or.inl (iInf₂_eq_top.2 fun ν hν => absurd ⟨ν, hν⟩ h)

theorem w985216 (b : w625153) (d : Scheme.v342224) (n : Scheme.w149693) : w002254 := fun F _ _ C => by
  have h : ∀ l, v259673 C l = 0 ↔ C.v718286 (l.valuation F).valuationSubring := fun l => by
    refine ⟨fun h => ?_, fun h => le_antisymm (iInf₂_le 0 (n F C _ (v254817 l) h)) bot_le⟩
    have := (d F _ (v254817 l)).1
    obtain e | ⟨ν, hν, e⟩ := w184962 C l
    · exact absurd (h.symm.trans e) ENat.zero_ne_top
    · obtain rfl : ν = 0 := Nat.cast_eq_zero.1 (e.symm.trans h)
      exact v392561 C _ hν
  exact ⟨(w820286 C b).subset fun l hl c => hl ((h l).2 c), h⟩

theorem exact (f : w002254) (h : w078805) : v307400 := fun g d ε hg hε => by
  obtain ⟨A, hA⟩ := h g d 2 ε hg le_rfl hε
  refine ⟨A, fun F _ _ C hd e => ?_⟩
  obtain ⟨f1, f2⟩ := f F C
  have c : ∀ l, (v259673 C l = ⊤ ∧ w353121 C l = 2 * g - 2) ∨ ∃ ν, w459834 C (l.valuation F).valuationSubring ν ∧
      v259673 C l = ν ∧ w353121 C l = min (2 * g - 2) (3 * ν) := fun l =>
    (w184962 C l).imp (fun t => ⟨t, by rw [w353121, t, e, ENat.mul_top (by simp), min_eq_left le_top, ENat.toNat_coe]⟩)
      fun ⟨ν, h1, h2⟩ => ⟨ν, h1, h2, by
        rw [w353121, h2, e, ← ENat.toNat_coe (min _ _), Nat.mono_cast.map_min, Nat.cast_mul, Nat.cast_ofNat]⟩
  have h1 := hA F C f1.toFinset (w353121 C) hd e (fun l hl => (f2 l).1 (by simpa using hl)) fun l _ => by
    obtain ⟨-, t⟩ | ⟨ν, hν, -, t⟩ := c l
    · exact Or.inl t.ge
    · exact (le_total (2 * g - 2) (3 * ν)).imp (fun _ => by omega) fun _ => ⟨ν, hν, by omega⟩
  rw [finsum_eq_sum_of_support_subset (s := f1.toFinset) _ fun l hl => by
    simpa using fun z : v259673 C l = 0 => left_ne_zero_of_mul hl (by simp [w353121, z]), Finset.mul_sum]
  have h2 : ∑ l ∈ f1.toFinset, (w353121 C l + ε) * Real.log (Ideal.absNorm l.asIdeal) ≤
      ∑ l ∈ f1.toFinset, (1 + ε) * (w353121 C l * Real.log (Ideal.absNorm l.asIdeal)) := Finset.sum_le_sum fun l hl => by
    have h3 : (1 : ℝ) ≤ w353121 C l := by
      obtain ⟨-, t⟩ | ⟨ν, -, s, t⟩ := c l
      · exact Nat.one_le_cast.2 (by omega)
      · have : ν ≠ 0 := fun z => f1.mem_toFinset.1 hl (by rw [s, z, Nat.cast_zero])
        exact Nat.one_le_cast.2 (by omega)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.log_natCast_nonneg _)
  push_cast at h1
  linarith

end w439130.w893729.w133511
