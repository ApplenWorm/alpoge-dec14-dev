import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w890919

theorem ring (hP : w298745) (F : Type) [Field F] [NumberField F]
    (w : NumberField.FinitePlace F) (O : ValuationSubring F) (hO : ∀ a, a ∈ O ↔ w a ≤ 1) :
    IsDiscreteValuationRing O ∧ Finite (IsLocalRing.ResidueField O) := by
  have e : O = IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime F w.maximalIdeal := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
    ext a
    rw [hO, hP F w.maximalIdeal a, NumberField.FinitePlace.mk_apply,
      NumberField.FinitePlace.norm_embedding_eq]
  subst e
  generalize w.maximalIdeal = l
  have w713276 := l.ne_bot
  have hd := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ w713276
    (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime F l)
  refine ⟨hd, ?_⟩
  have : Finite (NumberField.RingOfIntegers F ⧸ l.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient w713276
  exact Finite.of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal l.asIdeal _).toEquiv

theorem v288850 (w252588 : w999279) (w319278 : w597018) (w290224 : w746031) (M : v827334) (g : ℕ)
    (w : AbsoluteValue M.F ℝ) (hw : ∀ a, a ∈ (algebraMap M.O M.F).range ↔ w a ≤ 1)
    (hg : w782387 M.F M.K g) : w130293 M.K g w := by
  obtain ⟨Γ⟩ := w252588 M
  obtain ⟨-, -, -, hconst, -⟩ := w319278 M Γ
  obtain ⟨hgen, φ, hφ, w795580⟩ := w290224 M Γ g hg
  refine ⟨Γ.V, M.v760515, Γ.L, inferInstance, inferInstance, inferInstance, Γ.ρ, φ,
    fun a => (hconst a).trans (hw a), Γ.w069986, ?_, hgen, ?_, w795580⟩
  · ext y
    constructor
    · rintro ⟨f, ⟨a, ha⟩, rfl⟩
      have hm : algebraMap M.F M.K a ∈ Γ.V := ha ▸ f.2
      obtain ⟨b, rfl⟩ := (hconst a).1 hm
      have hf : f = ⟨_, Γ.base b⟩ := Subtype.ext (ha.symm.trans
        (IsScalarTower.algebraMap_apply M.O M.F M.K b).symm)
      exact ⟨IsLocalRing.residue M.O b, by rw [hf, Γ.const b]⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective c
      exact ⟨⟨_, Γ.base b⟩, ⟨algebraMap M.O M.F b,
        (IsScalarTower.algebraMap_apply M.O M.F M.K b).symm⟩, Γ.const b⟩
  · rintro ⟨c, hc⟩
    exact hφ (hc ▸ isAlgebraic_algebraMap c)

end w890919

theorem w890919 : w271142 := by
  intro w819823 w252588 w319278 w290224 w842082 F K _ _ _ _ w O 𝒜 g hO
  obtain ⟨w257657, hfin⟩ := w890919.ring w842082 F w O hO
  refine ⟨⟨w257657, hfin⟩, fun hA hg => ?_⟩
  have w990265 : w199692 F K := (((w819823 F K).1 g).1 hg).1
  have := Fintype.ofFinite (IsLocalRing.ResidueField O)
  have hw : ∀ a, a ∈ (algebraMap O F).range ↔ w.1 a ≤ 1 := fun a =>
    (⟨fun ⟨b, hb⟩ => hb ▸ b.2, fun h => ⟨⟨a, h⟩, rfl⟩⟩ : a ∈ (algebraMap O F).range ↔ a ∈ O).trans
      (hO a)
  exact w890919.v288850 w252588 w319278 w290224
    { O := O, F := F, K := K, function := w990265, w961102 := 𝒜, atlas := hA } g w.1 hw hg

end w439130.w285463
