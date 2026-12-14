import P.M49963
import P.M76739

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem w551523 {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V]
    [Module Ω V] {ν : w267866 L t → V → ℝ≥0} {W : Submodule Ω V} (h : w092911 ν W) :
    FiniteDimensional Ω W := by
  obtain ⟨_, N, r, e, hs, _⟩ := h
  subst hs
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

theorem w018104 {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V']
    [Module Ω V'] (g : V →ₗ[Ω] V') (W : Submodule Ω V) [FiniteDimensional Ω W] :
    finrank Ω (W.map g) + finrank Ω ↥(W ⊓ LinearMap.ker g) = finrank Ω W := by
  have h := LinearMap.finrank_range_add_finrank_ker (g.domRestrict W)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← h, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]

theorem w691132 {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V]
    [Module Ω V] (hd : w359346 L t V V V) {ν : w267866 L t → V → ℝ≥0} (h : w092911 ν ⊥) :
    w180682 ν ⊥ = 0 := by
  obtain ⟨h1, h2⟩ := hd.w720259 ν 0 ⊥ h
  rw [Submodule.map_bot, bot_inf_eq, sub_self] at h2
  rw [← h2]
  refine w986376 fun b v w573381 => ?_
  rw [(Submodule.mem_bot Ω).mp w573381, w488219 (h.1 b)]
  exact (w488219 ((Submodule.map_bot (0 : V →ₗ[Ω] V)) ▸ h1.1 b)).symm

theorem w013214 : w174793 := by
  intro hB L Ω _ _ _ t hx Y _ _ ν U u hU
  have hd := hB.2.degree L Ω t hx
  obtain ⟨hP, w513159⟩ := (hd Y Y Y).prod ν ν U U hU hU
  set μ : w267866 L t → Y × Y → ℝ≥0 := fun b p => ν b p.1 ⊔ ν b p.2 with hμ
  set f : Y × Y →ₗ[Ω] Y := LinearMap.fst Ω Y Y + u ∘ₗ LinearMap.snd Ω Y Y with hf
  set K : Submodule Ω (Y × Y) := U.prod U ⊓ LinearMap.ker f with w423438
  have hK : w092911 μ K := (hd (Y × Y) Y Y).sub μ (U.prod U) K hP inf_le_left
  obtain ⟨h2, w682118⟩ := (hd (Y × Y) Y Y).w720259 μ f (U.prod U) hP
  obtain ⟨h0, h0d⟩ := (hd (Y × Y) Y Y).w720259 μ (LinearMap.snd Ω Y Y) K hK
  have hKs : K ⊓ LinearMap.ker (LinearMap.snd Ω Y Y) = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨a, c⟩ ⟨⟨-, hk⟩, hs⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.snd_apply] at hs hk
    subst hs
    simp only [hf, LinearMap.add_apply, LinearMap.fst_apply, LinearMap.comp_apply,
      LinearMap.snd_apply, map_zero, add_zero] at hk
    simp [hk]
  have hbot : w180682 μ (K ⊓ LinearMap.ker (LinearMap.snd Ω Y Y)) = 0 := by
    rw [hKs]
    exact w691132 (hd (Y × Y) (Y × Y) (Y × Y)) ((hd (Y × Y) Y Y).sub μ K ⊥ hK bot_le)
  have := w551523 hU
  have := w551523 hP
  have := w551523 hK
  have r1 : finrank Ω ((U.prod U).map f) + finrank Ω K = finrank Ω (U.prod U) :=
    w018104 f (U.prod U)
  have w627419 : w180682 (fun b => v687809 (μ b) f (U.prod U)) ((U.prod U).map f) =
      w180682 μ (U.prod U) - w180682 μ K := w682118
  have r2 := w018104 (LinearMap.snd Ω Y Y) K
  rw [hKs, finrank_bot] at r2
  have w080042 : finrank Ω (U.prod U) = finrank Ω U + finrank Ω U := by
    rw [(Submodule.prodEquiv U U).finrank_eq, Module.finrank_prod]
  refine ⟨fun b => v687809 (μ b) (LinearMap.snd Ω Y Y) K, fun b => v687809 (μ b) f (U.prod U),
    K.map (LinearMap.snd Ω Y Y), (U.prod U).map f, h0, h2, by omega, by linarith, ?_, ?_⟩
  · intro b φ hφ h1
    obtain ⟨p, w859421, hps, hpn⟩ :=
      ((hB.2.norm Ω (Y × Y) Y b.1).w799526 (μ b) (LinearMap.snd Ω Y Y) K (hK.1 b)).2 φ hφ
    beta_reduce at h1
    rw [← hpn] at h1
    obtain ⟨⟨hp1, hp2⟩, hpk⟩ := w859421
    have hn : ν b p.1 ≤ 1 ∧ ν b p.2 ≤ 1 := sup_le_iff.mp h1
    simp only [LinearMap.snd_apply] at hps
    subst hps
    have hu : u p.2 = (-1 : Ω) • p.1 := by
      have : p.1 + u p.2 = 0 := hpk
      rw [neg_one_smul]
      exact eq_neg_of_add_eq_zero_right this
    refine ⟨hp2, hn.2, hu ▸ U.smul_mem _ hp1, ?_⟩
    rw [hu, w586524 (hU.1 b) _ hp1, Valuation.map_neg, Valuation.map_one, one_mul]
    exact hn.1
  · intro b φ hφ h1
    obtain ⟨p, w859421, hps, hpn⟩ :=
      ((hB.2.norm Ω (Y × Y) Y b.1).w799526 (μ b) f (U.prod U) (hP.1 b)).2 φ hφ
    beta_reduce at h1
    rw [← hpn] at h1
    obtain ⟨hp1, hp2⟩ := w859421
    have hn : ν b p.1 ≤ 1 ∧ ν b p.2 ≤ 1 := sup_le_iff.mp h1
    exact ⟨p.1, hp1, p.2, hp2, hn.1, hn.2, hps.symm⟩

end w439130.w893729.w657597
